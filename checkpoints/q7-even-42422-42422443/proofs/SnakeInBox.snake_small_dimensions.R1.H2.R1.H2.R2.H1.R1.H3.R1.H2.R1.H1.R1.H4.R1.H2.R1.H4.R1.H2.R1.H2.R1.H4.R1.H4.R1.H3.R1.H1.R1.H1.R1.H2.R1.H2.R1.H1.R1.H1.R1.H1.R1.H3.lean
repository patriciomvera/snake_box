import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s41457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8523849793) (lf 7231844330904412749838) (lf 57349)) (node (lf 123708011454621) (lf 810734803673841694) (lf 8781641078763290329156) (lf 123708011454621)) (node (lf 106115557073053) (lf 6862945483724127797272) (lf 106115557073053) (lf 106115557073053)) (node (lf 12913288357382577635406) (lf 9298276004821570879540) (lf 12913288357382577635406) (lf 12913288357382577635406))) (node (node (lf 10268778629) (lf 3457321) (lf 1343524) (lf 10268778629)) (node (lf 92919941079177) (lf 1026927928967725100) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940559313576148996) (lf 9371729701549977747484) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1612349146650951718) (lf 1144052858850623612) (lf 1612349146650951718) (lf 1612349146650951718))) (node (node (lf 10671562903) (lf 3539287) (lf 8117414153830718210074) (lf 10671562903)) (node (lf 1071961176731410574) (lf 1035935129162006586) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 647183) (lf 1008908581716049950) (lf 647183) (lf 647183)) (node (lf 9298240007368016167116) (lf 7305703361494888349704) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 8117414157133615939724) (lf 878297595049787416) (lf 8781541981979301953572) (lf 8117414157133615939724)) (node (lf 4362543129) (lf 131955757768790) (lf 4362543129) (lf 4362543129)) (node (lf 16711950551) (lf 7379562415175108132908) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 8707583855704349605900) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1138823) (lf 3514795) (lf 120955809267726) (lf 1138823)) (node (lf 55528357437477) (lf 131951999672350) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592287) (lf 9298023787849274884120) (lf 4362592287) (lf 4362592287)) (node (lf 9371954918371161194654) (lf 1144046259230720058) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 1206988890263601156) (lf 3391797) (lf 1949806) (lf 1206988890263601156)) (node (lf 1417261) (lf 954870335063883822) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 9150422815860589019164) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503794345) (lf 78074452492296) (lf 15503794345) (lf 15503794345))) (node (node (lf 88520954929289) (lf 3424615) (lf 108862389141536) (lf 88520954929289)) (node (lf 132503030849709) (lf 1026926277485690944) (lf 132503030849709) (lf 132503030849709)) (node (lf 22549217352) (lf 8486529181489698734110) (lf 22549217352) (lf 22549217352)) (node (lf 132507192058063) (lf 8781541966586139164680) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 86441664369572614550798358) (lf 131951597019160) (lf 120958896275516) (lf 86441664369572614550798358)) (node (lf 34638710399003) (lf 136354475368568) (lf 34638710399003) (lf 34638710399003)) (node (lf 1008923978503880856) (lf 1117015864433901612) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17114833147) (lf 122055186694156) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630618117) (lf 3260687) (lf 8191237152325639897102) (lf 4630618117)) (node (lf 8412490009117514285188) (lf 954855489308098600) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325167) (lf 1008893188418813980) (lf 17114325167) (lf 17114325167)) (node (lf 59930162520101) (lf 1144046259633373248) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 9597722761) (lf 3277117) (lf 129755526299716) (lf 9597722761)) (node (lf 130304812916909) (lf 864790093830291508) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646729) (lf 131956428996636) (lf 1646729) (lf 1646729)) (node (lf 1117024664285675688) (lf 107761266884616) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 6862900449933387776138) (lf 3391859) (lf 8191246169420499304480) (lf 6862900449933387776138)) (node (lf 16174817457) (lf 123158725681224) (lf 16174817457) (lf 16174817457)) (node (lf 51132995625029) (lf 8412553059507934543912) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175194289) (lf 8707502790911056789516) (lf 16175194289) (lf 16175194289))) (node (node (lf 122606218043535) (lf 810733704162213916) (lf 129757271130206) (lf 122606218043535)) (node (lf 35738222026781) (lf 131956831510630) (lf 35738222026781) (lf 35738222026781)) (node (lf 14832853147) (lf 1080969475362652206) (lf 14832853147) (lf 14832853147)) (node (lf 8389369917) (lf 8191237151226128269324) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 10134560903) (lf 3359007) (lf 103364428267546) (lf 10134560903)) (node (lf 15503581351) (lf 1144021519011135528) (lf 15503581351) (lf 15503581351)) (node (lf 106115557171361) (lf 6862963500321660567580) (lf 106115557171361) (lf 106115557171361)) (node (lf 16443613413) (lf 1135039061720793172) (lf 16443613413) (lf 16443613413))) (node (node (lf 1204243) (lf 3211601) (lf 90170288537626) (lf 1204243)) (node (lf 61026184060943) (lf 1135006071473012788) (lf 61026184060943) (lf 61026184060943)) (node (lf 1925315) (lf 8486258965512056012830) (lf 1925315) (lf 1925315)) (node (lf 68726792429613) (lf 6493992579054663139336) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10478164998020239958042) (lf 3359103) (lf 8117360116132747804708) (lf 10478164998020239958042)) (node (lf 466967) (lf 123159530987604) (lf 466967) (lf 466967)) (node (lf 1540282755446358038) (lf 8486529186987256873000) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8389599349) (lf 84671790792716) (lf 8389599349) (lf 8389599349))) (node (node (lf 1297071879269629976) (lf 1035913685531148316) (lf 8781641067768174051376) (lf 1297071879269629976)) (node (lf 68723570810909) (lf 1144050654123114616) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218715) (lf 1008908583192444980) (lf 139103322218715) (lf 139103322218715)) (node (lf 8523833439) (lf 96766553096206) (lf 8523833439) (lf 8523833439))))) (node (node (node (node (lf 548869) (lf 1729451534465302592) (lf 6493992582353198022670) (lf 548869)) (node (lf 15101075617) (lf 864777999202385950) (lf 8191345269503022563398) (lf 15101075617)) (node (lf 139100905971885) (lf 6862999526919656341528) (lf 139100905971885) (lf 139100905971885)) (node (lf 140202833862875) (lf 8486403096093294919738) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 13490266249) (lf 3391789) (lf 108862657576996) (lf 13490266249)) (node (lf 11342766217) (lf 1116999921515298860) (lf 11342766217) (lf 11342766217)) (node (lf 7822338331541218279556) (lf 1008905283046899740) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16040911015) (lf 1144050660901109880) (lf 16040911015) (lf 16040911015))) (node (node (lf 14429708439) (lf 3342685) (lf 8117459189826991996954) (lf 14429708439)) (node (lf 26941189365801) (lf 1116999922454822970) (lf 26941189365801) (lf 26941189365801)) (node (lf 7449862223) (lf 9297996769550045495326) (lf 7449862223) (lf 7449862223)) (node (lf 9298226494919463764140) (lf 7231970428395444469768) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 18144022454287) (lf 864774700667502616) (lf 8707863092075386617892) (lf 18144022454287)) (node (lf 8120639513) (lf 1135024763170685014) (lf 8120639513) (lf 8120639513)) (node (lf 16711868569) (lf 1008916279237083180) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 6936714439023520940044) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1204363) (lf 3211529) (lf 7231916388498450808846) (lf 1204363)) (node (lf 88255274378863047984037892) (lf 1135014319085289502) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8523341883) (lf 131956428963864) (lf 8523341883) (lf 8523341883)) (node (lf 15101321437) (lf 1080973874617188416) (lf 15101321437) (lf 15101321437))) (node (node (lf 11611119757) (lf 3522869) (lf 120958090969136) (lf 11611119757)) (node (lf 33538393350157) (lf 1026916381881040942) (lf 33538393350157) (lf 33538393350157)) (node (lf 40136939708425) (lf 1008911880116764700) (lf 40136939708425) (lf 40136939708425)) (node (lf 16711983305) (lf 6493893499862860808200) (lf 16711983305) (lf 16711983305))) (node (node (lf 10805780617) (lf 3178861) (lf 130852622024736) (lf 10805780617)) (node (lf 12953460911) (lf 131954281373760) (lf 12953460911) (lf 12953460911)) (node (lf 5839167571) (lf 7822194198753371848744) (lf 5839167571) (lf 5839167571)) (node (lf 140203773485287) (lf 8781650052977196253192) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 105014166282395) (lf 1134990678310223896) (lf 108864805060676) (lf 105014166282395)) (node (lf 11585104751533025091610) (lf 139653010251902) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 1117015867118911640) (lf 9298185928430976794668) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816747) (lf 7305703363693911605260) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 13221568645) (lf 3391763) (lf 8191246159524894654478) (lf 13221568645)) (node (lf 1368103) (lf 123158389915688) (lf 1368103) (lf 1368103)) (node (lf 4362592289) (lf 6420223628153316507676) (lf 4362592289) (lf 4362592289)) (node (lf 59930162274341) (lf 1135030264822464584) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 11879440521) (lf 3440961) (lf 129755660517446) (lf 11879440521)) (node (lf 130303739076749) (lf 954862086377865268) (lf 130303739076749) (lf 130303739076749)) (node (lf 876635) (lf 8486529180390187106332) (lf 876635) (lf 876635)) (node (lf 8255283307) (lf 129751499767816) (lf 8255283307) (lf 8255283307))) (node (node (lf 8043618172539877081226) (lf 3252619) (lf 8781650066171335786528) (lf 8043618172539877081226)) (node (lf 1387141674337476644) (lf 1035937878545055816) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 1531287650685304900) (lf 1008911880922071080) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 958563) (lf 90169349013516) (lf 958563) (lf 958563))) (node (node (lf 8191210140627843104918) (lf 864776899690758172) (lf 8707709976285125509168) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 1135033559263707238) (lf 68723570860085) (lf 68723570860085)) (node (lf 14698569883) (lf 9298113871936450363438) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180221) (lf 8191246158425383026700) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 11208351879) (lf 3178785) (lf 122056126218266) (lf 11208351879)) (node (lf 22542605918217) (lf 878300894926897196) (lf 22542605918217) (lf 22542605918217)) (node (lf 869299194305052832) (lf 9150359765465805717532) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443547813) (lf 9150621006130030886998) (lf 16443547813) (lf 16443547813))) (node (node (lf 10403111059) (lf 3342673) (lf 96767358402586) (lf 10403111059)) (node (lf 11142328850567662002214) (lf 864793392365174842) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8634058124478226382986) (lf 7822194193255813709854) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13429788191944845590572) (lf 8117306057544056471560) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 103914654638235) (lf 3473791) (lf 7231970443788607258660) (lf 103914654638235)) (node (lf 1515687) (lf 131955623551060) (lf 1515687) (lf 1515687)) (node (lf 14430134471) (lf 9298275998224501112872) (lf 14430134471) (lf 14430134471)) (node (lf 8389566565) (lf 7305604284502109274124) (lf 8389566565) (lf 8389566565))) (node (node (lf 123705863954589) (lf 1116978478823964700) (lf 7305793462074738245692) (lf 123705863954589)) (node (lf 106115557187757) (lf 5829873772398985314328) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103322218653) (lf 9150422829054728552500) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523604031) (lf 120955809267726) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 548871) (lf 3162371) (lf 8117306060842591354894) (lf 548871)) (node (lf 11208532131) (lf 954870333990141982) (lf 8781650087062056714310) (lf 11208532131)) (node (lf 9298023808194401697964) (lf 8486313005409049673752) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202833862815) (lf 131956429242426) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 122891) (lf 3457327) (lf 130852890460196) (lf 122891)) (node (lf 101716168319113) (lf 1144021519279570988) (lf 101716168319113) (lf 101716168319113)) (node (lf 1630279) (lf 9150395794262824747036) (lf 1630279) (lf 1630279)) (node (lf 16175128805) (lf 6051162634893771505672) (lf 16175128805) (lf 16175128805))) (node (node (lf 18143619768329) (lf 3342687) (lf 8781650062872800903194) (lf 18143619768329)) (node (lf 11215908654132681343016) (lf 900825487919087680) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16040714439) (lf 9371846796239801221150) (lf 16040714439) (lf 16040714439)) (node (lf 69826438324271) (lf 7305793433487435923464) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 34636831121423) (lf 954846693215076376) (lf 107763951239216) (lf 34636831121423)) (node (lf 16711622837) (lf 125359359090788) (lf 16711622837) (lf 16711622837)) (node (lf 16711852233) (lf 7896161321232462676012) (lf 16711852233) (lf 16711852233)) (node (lf 16712114361) (lf 8191093036038052151308) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 1597587) (lf 3195149) (lf 8707655914397899292686) (lf 1597587)) (node (lf 125906229436579) (lf 783718703467708456) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 9150620972045170425880) (lf 12953575611) (lf 12953575611)) (node (lf 123709958095008) (lf 9298122889031309770816) (lf 123709958095008) (lf 123709958095008))) (node (node (lf 9961448981879698046982) (lf 3473719) (lf 107764756545596) (lf 9961448981879698046982)) (node (lf 59927477723173) (lf 131953073414190) (lf 59927477723173) (lf 59927477723173)) (node (lf 13490512069) (lf 1080973872201269276) (lf 13490512069) (lf 13490512069)) (node (lf 16712081577) (lf 8190993954647226564616) (lf 16712081577) (lf 16712081577))) (node (node (lf 1269787) (lf 3309933) (lf 8191147090228696973344) (lf 1269787)) (node (lf 11879686313) (lf 1135012668542779456) (lf 11879686313) (lf 11879686313)) (node (lf 5839151123) (lf 9371720700947792756776) (lf 5839151123) (lf 5839151123)) (node (lf 9372026984762366017742) (lf 6051171644292049518604) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 105014166282383) (lf 711654512359882780) (lf 130855037943876) (lf 105014166282383)) (node (lf 104466222637210) (lf 131956697292900) (lf 104466222637210) (lf 104466222637210)) (node (lf 8255152219) (lf 1144046258291195948) (lf 8255152219) (lf 8255152219)) (node (lf 16846119099) (lf 8781442889593360089100) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1105927) (lf 3424537) (lf 8707854072781503954958) (lf 1105927)) (node (lf 6912598055) (lf 1035935127954047016) (lf 6912598055) (lf 6912598055)) (node (lf 4362543153) (lf 1008898685977034780) (lf 4362543153) (lf 4362543153)) (node (lf 13134604253569890156580) (lf 1135039060915486792) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 11879587981) (lf 3227973) (lf 130856648556636) (lf 11879587981)) (node (lf 1062946280693858444) (lf 123157383045172) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1794253) (lf 9298194926834138529820) (lf 1794253) (lf 1794253)) (node (lf 15906726115) (lf 84671522357256) (lf 15906726115) (lf 15906726115))) (node (node (lf 51129505521691) (lf 3449251) (lf 108862657576996) (lf 51129505521691)) (node (lf 103916265447589) (lf 1117002668079775816) (lf 103916265447589) (lf 103916265447589)) (node (lf 14832804037) (lf 9150539916047970631720) (lf 14832804037) (lf 14832804037)) (node (lf 1666398940121808978) (lf 107761535320076) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 1318945) (lf 954848892238331932) (lf 8707746005082144538672) (lf 1318945)) (node (lf 35738221977645) (lf 136355549110392) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718605909) (lf 8486529190285791756334) (lf 68725718605909) (lf 68725718605909)) (node (lf 139104664395965) (lf 8781641047976964751372) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1122313) (lf 3326241) (lf 96767761055776) (lf 1122313)) (node (lf 31338833158153) (lf 900814488306286603) (lf 31338833158153) (lf 31338833158153)) (node (lf 581699) (lf 6862972507520915324956) (lf 581699) (lf 581699)) (node (lf 130307497435301) (lf 131956832206950) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1237015) (lf 3473749) (lf 122056126218266) (lf 1237015)) (node (lf 105015240155279) (lf 954865384912748602) (lf 105015240155279) (lf 105015240155279)) (node (lf 15906611405) (lf 9297933719155262193694) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639725) (lf 103363220307976) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 121508719730843) (lf 16107266115) (lf 7305793448880598712356) (lf 121508719730843)) (node (lf 1368215) (lf 1135023663659057236) (lf 1368215) (lf 1368215)) (node (lf 14430036119) (lf 1080962878158569516) (lf 14430036119) (lf 14430036119)) (node (lf 7852564533) (lf 6051252709085342334988) (lf 7852564533) (lf 7852564533))) (node (node (lf 12953329823) (lf 1144000076588236828) (lf 8191246184813662093372) (lf 12953329823)) (node (lf 103916399665309) (lf 6862891440528599253016) (lf 103916399665309) (lf 103916399665309)) (node (lf 9298167940976811344028) (lf 9298023803242437673012) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 140204578824383) (lf 6051225688587089690638) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 96766553096206) (lf 1138821)) (node (lf 24741763391523) (lf 1026907585788018718) (lf 8781713149551467921500) (lf 24741763391523)) (node (lf 9298023808193998979228) (lf 1008908581313396760) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140202699579551) (lf 9298185936127558189114) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1269899) (lf 3211569) (lf 1622086) (lf 1269899)) (node (lf 12416589993) (lf 864786795295408174) (lf 12416589993) (lf 12416589993)) (node (lf 127008023060679) (lf 1008908581581832220) (lf 127008023060679) (lf 127008023060679)) (node (lf 16175128777) (lf 7305541231908302716936) (lf 16175128777) (lf 16175128777))) (node (node (lf 1261038684137005078) (lf 3457381) (lf 8191093047033168429088) (lf 1261038684137005078)) (node (lf 1369129474381414440) (lf 963875882702389312) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16040714383) (lf 1035951070201561118) (lf 16040714383) (lf 16040714383)) (node (lf 13503584176538449985582) (lf 8781532959386884407304) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 34636696870927) (lf 123158389784600) (lf 129754184122416) (lf 34636696870927)) (node (lf 12416524441) (lf 16107962379) (lf 12416524441) (lf 12416524441)) (node (lf 15101141145) (lf 9371900847131911159852) (lf 15101141145) (lf 15101141145)) (node (lf 8389615707) (lf 103363488743436) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 872488965) (lf 3326221) (lf 8117414147233648443406) (lf 872488965)) (node (lf 125906229502117) (lf 864783496760524840) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819325103) (lf 6420178592157042720796) (lf 12819325103) (lf 12819325103)) (node (lf 15504007331) (lf 1144037463540351040) (lf 15504007331) (lf 15504007331))) (node (node (lf 10671480967) (lf 3391803) (lf 130854501072956) (lf 10671480967)) (node (lf 103915728511141) (lf 1135002772938129454) (lf 103915728511141) (lf 103915728511141)) (node (lf 13490512009) (lf 9298113862040845713436) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664420122792) (lf 90169080578056) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 85232590831888008332066826) (lf 3285391) (lf 8117414157129253093408) (lf 85232590831888008332066826)) (node (lf 16174686381) (lf 954873085252239432) (lf 16174686381) (lf 16174686381)) (node (lf 14698602707) (lf 9150368779262130241576) (lf 14698602707) (lf 14698602707)) (node (lf 9372026984762097385646) (lf 7231763265011608305676) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 122606218076311) (lf 774704907143184412) (lf 130855172161606) (lf 122606218076311)) (node (lf 137451705688218) (lf 1135032459752079460) (lf 137451705688218) (lf 137451705688218)) (node (lf 6376087579) (lf 8486313017503677579310) (lf 6376087579) (lf 6376087579)) (node (lf 8389615709) (lf 8707709956493916209164) (lf 8389615709) (lf 8389615709)))) (node (node (node (lf 1543626759) (lf 3162395) (lf 87971265249306) (lf 1543626759)) (node (lf 15503532199) (lf 1116999921246863400) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 9150341751067296202780) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369789605) (lf 1026943874570682452) (lf 15369789605) (lf 15369789605))) (node (node (lf 96766553849992) (lf 3227975) (lf 87971265249306) (lf 96766553849992)) (node (lf 1433647) (lf 1035935128759353396) (lf 1433647) (lf 1433647)) (node (lf 1794255) (lf 9298275991627431346204) (lf 1794255) (lf 1794255)) (node (lf 1126030764565946594) (lf 6493974564656153624584) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 33537319477261) (lf 3187075) (lf 130852890460196) (lf 33537319477261)) (node (lf 1098981675520925860) (lf 1144024265844047944) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098999269653364932) (lf 131956429094952) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056419) (lf 129751768203276) (lf 2056419) (lf 2056419))) (node (node (lf 35736342732825) (lf 123155772432412) (lf 8707755012281399296048) (lf 35736342732825)) (node (lf 68723839311917) (lf 139654083993726) (lf 68723839311917) (lf 68723839311917)) (node (lf 1567303803656110108) (lf 1144046258425413678) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1139548161054572732) (lf 84671925010446) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 9740205152082650513412) (lf 3309861) (lf 120957017227296) (lf 9740205152082650513412)) (node (lf 10920724715757726105608) (lf 123156845395979) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1859779) (lf 8486285986010308657180) (lf 1859779) (lf 1859779)) (node (lf 61029808365639) (lf 138554573062268) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 2080563219) (lf 3408215) (lf 7305703371390492999706) (lf 2080563219)) (node (lf 131404458745999) (lf 123158390063162) (lf 131404458745999) (lf 131404458745999)) (node (lf 1695823) (lf 1008905283181117470) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 122054918258696) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 121508719730829) (lf 756688309610414104) (lf 8781532974780047196196) (lf 121508719730829)) (node (lf 3825639465) (lf 123159664746582) (lf 3825639465) (lf 3825639465)) (node (lf 14430150857) (lf 1080966176693501996) (lf 14430150857) (lf 14430150857)) (node (lf 16712114389) (lf 7231844329804901122060) (lf 16712114389) (lf 16712114389))) (node (node (lf 106113677893785) (lf 774706006654812190) (lf 8191246189211708604484) (lf 106113677893785)) (node (lf 139100906021021) (lf 8486204919017992585240) (lf 139100906021021) (lf 139100906021021)) (node (lf 1826911) (lf 131956429193268) (lf 1826911) (lf 1826911)) (node (lf 140204511576254) (lf 8191048001141289992206) (lf 140204511576254) (lf 140204511576254)))))) (node (node (node (node (node (lf 90117) (lf 8523817025) (lf 7305631307199385174030) (lf 90117)) (node (lf 12953329817) (lf 878300893987373086) (lf 8707863109667572662340) (lf 12953329817)) (node (lf 139101174472877) (lf 1008898685708599320) (lf 139101174472877) (lf 139101174472877)) (node (lf 12913148743045081579550) (lf 1080969476167958586) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 92919001325701) (lf 3506473) (lf 96768029491236) (lf 92919001325701)) (node (lf 11342766245) (lf 131952939196460) (lf 11342766245) (lf 11342766245)) (node (lf 11953940565910645915652) (lf 6862999529118679597084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040911075) (lf 9150621013826612281444) (lf 16040911075) (lf 16040911075))) (node (node (lf 14429659287) (lf 3195229) (lf 8781496940485470027802) (lf 14429659287)) (node (lf 8781505959783715618958) (lf 131953878720570) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6375989319) (lf 8412553054010376405022) (lf 6375989319) (lf 6375989319)) (node (lf 9298240007368016167084) (lf 8117360100739585015816) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 990895282651873420) (lf 810731505138958360) (lf 8191345250811324891172) (lf 990895282651873420)) (node (lf 8120705081) (lf 131955758227542) (lf 8120705081) (lf 8120705081)) (node (lf 15101255833) (lf 1008911881190506540) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 8781370831999322030092) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1204359) (lf 3547567) (lf 122055320911886) (lf 1204359)) (node (lf 55528894308389) (lf 131954482855966) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523358271) (lf 9371846792941266337816) (lf 8523358271) (lf 8523358271)) (node (lf 9371954918371161129118) (lf 9298276008120105762874) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1206988891270258698) (lf 3424565) (lf 103365904662576) (lf 1206988891270258698)) (node (lf 33538393350181) (lf 963865987097739310) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 9297996768450533867548) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712081637) (lf 5903597689503081414664) (lf 16712081637) (lf 16712081637))) (node (node (lf 10805780631) (lf 3457383) (lf 120957017227296) (lf 10805780631)) (node (lf 106114751783081) (lf 1026927930309902400) (lf 106114751783081) (lf 106114751783081)) (node (lf 2752590) (lf 9150620975343705309214) (lf 2752590) (lf 2752590)) (node (lf 132507192058031) (lf 8191345235418162102280) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86441664369572614550765582) (lf 131954482806808) (lf 122058407919676) (lf 86441664369572614550765582)) (node (lf 67624059232283) (lf 136354475827320) (lf 67624059232283) (lf 67624059232283)) (node (lf 1117015867253227672) (lf 1135030262943416364) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599019) (lf 129751768203276) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630814725) (lf 3293455) (lf 8707745986390446866446) (lf 4630814725)) (node (lf 8412526037914533249156) (lf 954870334661230632) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 17114325151) (lf 8486213928416270598172) (lf 17114325151) (lf 17114325151)) (node (lf 55531981545509) (lf 1080981571735568456) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 10805698701) (lf 3350935) (lf 130855037943876) (lf 10805698701)) (node (lf 130304007577741) (lf 878307492533633076) (lf 130304007577741) (lf 130304007577741)) (node (lf 745551) (lf 1117015863360159772) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 108860778528776) (lf 1925227) (lf 1925227))) (node (node (lf 8043492070650799079562) (lf 3473779) (lf 8707854082677108604960) (lf 8043492070650799079562)) (node (lf 8855301943827497320616) (lf 1026930675532202056) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 64327672045637) (lf 8486340035802906968104) (lf 64327672045637) (lf 64327672045637)) (node (lf 16175177905) (lf 8781289767206029213708) (lf 16175177905) (lf 16175177905))) (node (node (lf 122608365592719) (lf 878300893853155356) (lf 130856782774366) (lf 122608365592719)) (node (lf 68723839311931) (lf 131956831969382) (lf 68723839311931) (lf 68723839311931)) (node (lf 14967070931) (lf 9298059828740921819182) (lf 14967070931) (lf 14967070931)) (node (lf 68726792364093) (lf 8707745985290935238668) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 11208302727) (lf 3408159) (lf 107762474844186) (lf 11208302727)) (node (lf 15503515783) (lf 783720902490964012) (lf 15503515783) (lf 15503515783)) (node (lf 106115557105825) (lf 7084324429206577840156) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676933) (lf 9298276022413756923988) (lf 15906676933) (lf 15906676933))) (node (node (lf 1812127763) (lf 3244369) (lf 7231862351899992031258) (lf 1812127763)) (node (lf 61026049777679) (lf 1135014320561684532) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925339) (lf 9150341752166807830558) (lf 1925339) (lf 1925339)) (node (lf 1639378441399517284) (lf 6936714436824497684488) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 85837127663781805736280076) (lf 3383707) (lf 8191147092427720228900) (lf 85837127663781805736280076)) (node (lf 319511) (lf 1026937272601968724) (lf 319511) (lf 319511)) (node (lf 1540278906820018198) (lf 9298185926231953539112) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8121131109) (lf 6493947545257412608012) (lf 8121131109) (lf 8121131109))) (node (node (lf 1297071879269613592) (lf 1035935127148740636) (lf 8707863098672456384560) (lf 1297071879269613592)) (node (lf 68723570745373) (lf 1144050657881211000) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218709) (lf 8412553066105004310580) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523833407) (lf 103363622961166) (lf 8523833407) (lf 8523833407))))) (node (node (node (node (lf 90119) (lf 211114689265728) (lf 6936714440123032567822) (lf 90119)) (node (lf 8265006124671624773784) (lf 878307491057238046) (lf 8707854103567829532742) (lf 8265006124671624773784)) (node (lf 139100905971869) (lf 7896017195049270280216) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862871) (lf 9150485882748046737466) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 7379454317793297612932) (lf 3440941) (lf 120957285662756) (lf 7379454317793297612932)) (node (lf 101716705222821) (lf 1135001673426501676) (lf 101716705222821) (lf 101716705222821)) (node (lf 8412634141899923931268) (lf 8412526031313100505116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15503777959) (lf 1144052859924365436) (lf 15503777959) (lf 15503777959))) (node (node (lf 14429642887) (lf 3162463) (lf 8191246166121964421146) (lf 14429642887)) (node (lf 35737416622125) (lf 1135009370007896122) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989263) (lf 7379562407478526738462) (lf 6375989263) (lf 6375989263)) (node (lf 9298240007367613317292) (lf 7305757404690416893960) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 52229017165851) (lf 878307490654584856) (lf 8781650068370359042084) (lf 52229017165851)) (node (lf 12953526453) (lf 1135024766928781398) (lf 12953526453) (lf 12953526453)) (node (lf 15101239497) (lf 1080973873275011116) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 7231862344203410636812) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1335435) (lf 3227913) (lf 7305703364793423233038) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 1144001176099864606) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4228243487) (lf 1117015863091724312) (lf 4228243487) (lf 4228243487)) (node (lf 123710025212065) (lf 9371846814931498893376) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 13758734477) (lf 3359031) (lf 122057602613296) (lf 13758734477)) (node (lf 59927477755949) (lf 1026927929101942830) (lf 59927477755949) (lf 59927477755949)) (node (lf 4899528713) (lf 1080969474154692636) (lf 4899528713) (lf 4899528713)) (node (lf 16711983273) (lf 7231763262812585050120) (lf 16711983273) (lf 16711983273))) (node (node (lf 12416458905) (lf 3195245) (lf 7231916398394055458848) (lf 12416458905)) (node (lf 132504104607919) (lf 131954483134528) (lf 132504104607919) (lf 132504104607919)) (node (lf 6107603027) (lf 1008900885805629480) (lf 6107603027) (lf 6107603027)) (node (lf 140203773485231) (lf 78074720927756) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 122606352326811) (lf 1135014318682636312) (lf 120959433146436) (lf 122606352326811)) (node (lf 105016045559963) (lf 139653010710654) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794139) (lf 9371972904725949218860) (lf 1794139) (lf 1794139)) (node (lf 17114816731) (lf 8117360102938608271372) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 11074117765) (lf 3522835) (lf 8707754993589701623822) (lf 11074117765)) (node (lf 2751782947) (lf 1026913083346157608) (lf 2751782947) (lf 2751782947)) (node (lf 35738221944865) (lf 6641584557038233780252) (lf 35738221944865) (lf 35738221944865)) (node (lf 64328208785445) (lf 1144037464077221960) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 11879587983) (lf 3547567) (lf 130855172161606) (lf 11879587983)) (node (lf 130304812884109) (lf 954870335466537012) (lf 130304812884109) (lf 130304812884109)) (node (lf 12175328519692063621130) (lf 9150611967044938924060) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 7449960547) (lf 130851011411976) (lf 7449960547) (lf 7449960547))) (node (node (lf 1286173) (lf 3375481) (lf 96768029491236) (lf 1286173)) (node (lf 11363716799950966136868) (lf 131954817695755) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804051) (lf 9371846801737359360040) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 1146892) (lf 958547) (lf 958547))) (node (node (lf 8191210140627843104910) (lf 878307490923020316) (lf 7305793455477668479024) (lf 8191210140627843104910)) (node (lf 33539064438813) (lf 1135033563021803622) (lf 33539064438813) (lf 33539064438813)) (node (lf 16846119067) (lf 1026943872020545582) (lf 16846119067) (lf 16846119067)) (node (lf 139105067049149) (lf 8707754992490189996044) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 13355835527) (lf 3211553) (lf 129752707727386) (lf 13355835527)) (node (lf 26940786663433) (lf 878304193461829676) (lf 26940786663433) (lf 26940786663433)) (node (lf 869299194036617376) (lf 9297933718055750565916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369543845) (lf 1144046261109768278) (lf 15369543845) (lf 15369543845))) (node (node (lf 14161207443) (lf 3375445) (lf 103364428267546) (lf 14161207443)) (node (lf 91277957943850287122137102) (lf 878307492936286266) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14832738501) (lf 1008900885134540830) (lf 14832738501) (lf 14832738501)) (node (lf 1639378441399468076) (lf 8707601867903835865096) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 121506840682651) (lf 3211649) (lf 7305757420083579682852) (lf 121506840682651)) (node (lf 1515671) (lf 131955624009812) (lf 1515671) (lf 1515671)) (node (lf 14430134423) (lf 1008901985585709100) (lf 14430134423) (lf 14430134423)) (node (lf 8389566549) (lf 8117261023746805940236) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805829785) (lf 1116999920441557020) (lf 8707746011679214305340) (lf 10805829785)) (node (lf 106115557187741) (lf 6198808653873847435288) (lf 106115557187741) (lf 106115557187741)) (node (lf 139103053717661) (lf 9297996781644673400884) (lf 139103053717661) (lf 139103053717661)) (node (lf 69827243532351) (lf 122055320911886) (lf 69827243532351) (lf 69827243532351))))) (node (node (node (node (lf 548883) (lf 3187075) (lf 8191093037137563779086) (lf 548883)) (node (lf 15235063971) (lf 963857191004717086) (lf 8781713137456840015942) (lf 15235063971)) (node (lf 9298023808194401697948) (lf 9150395792063801491480) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699612375) (lf 1117015865373425722) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 221195) (lf 3506479) (lf 1441840) (lf 221195)) (node (lf 12416524453) (lf 878300895061114926) (lf 12416524453) (lf 12416524453)) (node (lf 56630687899719) (lf 9297969746852769595420) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999717) (lf 76974940848136) (lf 16711999717) (lf 16711999717))) (node (node (lf 31338296188937) (lf 3514795) (lf 90170691190816) (lf 31338296188937)) (node (lf 1369121227842879528) (lf 900827140743299136) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 13893165199) (lf 1008923974879068190) (lf 13893165199) (lf 13893165199)) (node (lf 69826438291503) (lf 8117450172732132589576) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 52229017165839) (lf 954870333587488792) (lf 108863462883376) (lf 52229017165839)) (node (lf 12953526441) (lf 125359359549540) (lf 12953526441) (lf 12953526441)) (node (lf 14295834777) (lf 1008922876306948140) (lf 14295834777) (lf 14295834777)) (node (lf 2039993) (lf 8707601870102859120652) (lf 2039993) (lf 2039993)))) (node (node (node (lf 1597603) (lf 3244301) (lf 8781442890692871716878) (lf 1597603)) (node (lf 99517413531813) (lf 878297596123529256) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 9298194924635115274264) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 131956429291584) (lf 6913040483) (lf 6913040483))) (node (node (lf 9961593097067773902854) (lf 3506487) (lf 108864268189756) (lf 9961593097067773902854)) (node (lf 59926403915789) (lf 131954482987054) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 9298059818845317169180) (lf 110514274869385) (lf 110514274869385)) (node (lf 16174882985) (lf 8707502788712033533960) (lf 16174882985) (lf 16174882985))) (node (node (lf 17044376608787) (lf 3342701) (lf 8781442900588476366880) (lf 17044376608787)) (node (lf 132503030833321) (lf 1135014321366990912) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430150867) (lf 6641611585233067819048) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762366017710) (lf 78074720927756) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 122606352326799) (lf 878288799225069596) (lf 120959567364166) (lf 122606352326799)) (node (lf 137451705696443) (lf 131956697751652) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869851) (lf 9298276000423524368428) (lf 6241869851) (lf 6241869851)) (node (lf 9372081034554964132026) (lf 7231970430594467725324) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1006706695) (lf 3473689) (lf 8781641049076476379150) (lf 1006706695)) (node (lf 11342766243) (lf 131952670761000) (lf 11342766243) (lf 11342766243)) (node (lf 4362543137) (lf 8412471988117571960860) (lf 4362543137) (lf 4362543137)) (node (lf 13134604257418382180388) (lf 1144046260170244168) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 11879587977) (lf 3293509) (lf 129757271130206) (lf 11879587977)) (node (lf 1062952877965025420) (lf 123158390014004) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925325) (lf 1117024659453181980) (lf 1925325) (lf 1925325)) (node (lf 16846266603) (lf 6493947543058389352456) (lf 16846266603) (lf 16846266603))) (node (node (lf 33537051025421) (lf 3473785) (lf 120957285662756) (lf 33537051025421)) (node (lf 134702591025317) (lf 1117002671837872200) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443482325) (lf 9150548923247225389096) (lf 16443482325) (lf 16443482325)) (node (lf 2056437) (lf 108861046964236) (lf 2056437) (lf 2056437))) (node (node (lf 18144022470681) (lf 954870333855924252) (lf 8781532981377116962864) (lf 18144022470681)) (node (lf 35738221977629) (lf 136355549569144) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294557) (lf 9298185929530488422446) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104127525053) (lf 8707863078881247084556) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 40134926082057) (lf 3359011) (lf 103364830920736) (lf 40134926082057)) (node (lf 31339370061833) (lf 900814492802809900) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 7895990175650529263644) (lf 1614019) (lf 1614019)) (node (lf 134705543946405) (lf 1117019166458445926) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1677910035) (lf 3490133) (lf 129752707727386) (lf 1677910035)) (node (lf 131404458762415) (lf 954870335869190202) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832738445) (lf 9371720695450234617886) (lf 14832738445) (lf 14832738445)) (node (lf 139104396091621) (lf 107761266884616) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 103914654638221) (lf 702645114081869848) (lf 8117450188125295378468) (lf 103914654638221)) (node (lf 104465954029718) (lf 1135023667417153620) (lf 104465954029718) (lf 104465954029718)) (node (lf 122609976631447) (lf 9297969755648862617644) (lf 122609976631447) (lf 122609976631447)) (node (lf 7852433461) (lf 87970325725196) (lf 7852433461) (lf 7852433461))) (node (node (lf 15100813471) (lf 1144021518205829148) (lf 8707755018878469062716) (lf 15100813471)) (node (lf 139100906021045) (lf 7895909108658213191704) (lf 139100906021045) (lf 139100906021045)) (node (lf 9298167940976811278492) (lf 1008916279773954100) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140203773386943) (lf 84671925010446) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 1204357) (lf 3416479) (lf 103363622961166) (lf 1204357)) (node (lf 55528088969251) (lf 1026927928028200990) (lf 8781713150650979549278) (lf 55528088969251)) (node (lf 1564735) (lf 8412553050711841521688) (lf 1564735) (lf 1564735)) (node (lf 140202699514015) (lf 9150620990736868098106) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1155085) (lf 3309873) (lf 1802332) (lf 1155085)) (node (lf 11879653513) (lf 878307492130979886) (lf 11879653513) (lf 11879653513)) (node (lf 8486466157489772093634) (lf 8412553052910864777244) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175128745) (lf 8117197971152999383048) (lf 16175128745) (lf 16175128745))) (node (node (lf 1261038683667218440) (lf 3539301) (lf 8781388857392947822624) (lf 1261038683667218440)) (node (lf 97318524526761) (lf 963877535526600768) (lf 97318524526761) (lf 97318524526761)) (node (lf 1071978770998018190) (lf 131956429013022) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13503584176538181550126) (lf 8117459179931387346952) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 52228882915343) (lf 1026904287253135384) (lf 130853695766576) (lf 52228882915343)) (node (lf 16711622825) (lf 16107962507) (lf 16711622825) (lf 16711622825)) (node (lf 16711950489) (lf 1008923975818592300) (lf 16711950489) (lf 16711950489)) (node (lf 8389615675) (lf 107761535320076) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483101701) (lf 3162383) (lf 8781496933888400261134) (lf 2483101701)) (node (lf 125906229436549) (lf 878307491728326696) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819325087) (lf 6641539521041959993372) (lf 12819325087) (lf 12819325087)) (node (lf 8634112179769926238370) (lf 1080989267780206656) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 11745353871) (lf 3440955) (lf 108864805060676) (lf 11745353871)) (node (lf 97318390243469) (lf 1135014320159031342) (lf 97318390243469) (lf 97318390243469)) (node (lf 1646789) (lf 1008923974744850460) (lf 1646789) (lf 1646789)) (node (lf 1080990369708572840) (lf 1114120) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 85232590957989897477251082) (lf 3309935) (lf 8781496943784004911136) (lf 85232590957989897477251082)) (node (lf 12953460905) (lf 963880280748900424) (lf 12953460905) (lf 12953460905)) (node (lf 14430134419) (lf 6862999535715749363752) (lf 14430134419) (lf 14430134419)) (node (lf 9372022478413690945710) (lf 7305550241306580729868) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 105014032031887) (lf 878296495806578716) (lf 122060555403356) (lf 105014032031887)) (node (lf 1548349) (lf 1135032463510175844) (lf 1548349) (lf 1548349)) (node (lf 14967087323) (lf 8412553062806469427246) (lf 14967087323) (lf 14967087323)) (node (lf 8389566557) (lf 8781496932788888633356) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 2617368583) (lf 3195163) (lf 90170288537626) (lf 2617368583)) (node (lf 11745419427) (lf 1134999474403246120) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421857) (lf 9297915703657241051164) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497681093) (lf 131956429455444) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 96767761825932) (lf 3162443) (lf 6493974574551758274586) (lf 96767761825932)) (node (lf 26941189316623) (lf 131953476067380) (lf 26941189316623) (lf 26941189316623)) (node (lf 1925327) (lf 9372080982320913285148) (lf 1925327) (lf 1925327)) (node (lf 1941613) (lf 7305631303900850290696) (lf 1941613) (lf 1941613))) (node (node (lf 51129505521677) (lf 3219847) (lf 6936768495413189017636) (lf 51129505521677)) (node (lf 134153036562613) (lf 1144024269602144328) (lf 134153036562613) (lf 134153036562613)) (node (lf 1761367) (lf 1117015864165466152) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 130851279847436) (lf 2056403) (lf 2056403))) (node (node (lf 10625612834976808796184) (lf 123158389817372) (lf 8781541988576371720240) (lf 10625612834976808796184)) (node (lf 68723839311901) (lf 139654084452478) (lf 68723839311901) (lf 68723839311901)) (node (lf 1567320846287716380) (lf 9298276001523035996206) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1139548160517701820) (lf 87970459942926) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10268778631) (lf 3375401) (lf 122056528871456) (lf 10268778631)) (node (lf 10920724719606218145800) (lf 123156846174252) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1613893) (lf 1080959578549895196) (lf 1613893) (lf 1613893)) (node (lf 1612349146651181126) (lf 139654084690046) (lf 1612349146651181126) (lf 1612349146651181126))) (node (node (lf 5838659603) (lf 3424599) (lf 8117360110635189665818) (lf 5838659603)) (node (lf 855780697969049742) (lf 1026922978950807610) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 647239) (lf 8486313008707584557086) (lf 647239) (lf 647239)) (node (lf 139104127590605) (lf 129751499767816) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 846764701413228684) (lf 878294296514854936) (lf 8117459195324550135844) (lf 846764701413228684)) (node (lf 3825639449) (lf 123159665205334) (lf 3825639449) (lf 3825639449)) (node (lf 16711868629) (lf 9150422824656682041388) (lf 16711868629) (lf 16711868629)) (node (lf 16712114357) (lf 7305631306099873546252) (lf 16712114357) (lf 16712114357))) (node (node (lf 123705863938201) (lf 878296495940796446) (lf 8707755023276515573828) (lf 123705863938201)) (node (lf 106115557138605) (lf 9150287705672744402968) (lf 106115557138605) (lf 106115557138605)) (node (lf 52232909938719) (lf 1135030263480287284) (lf 52232909938719) (lf 52232909938719)) (node (lf 140203706269886) (lf 6051252710184853962766) (lf 140203706269886) (lf 140203706269886)))))) (node (node (node (node (node (lf 155653) (lf 8389599297) (lf 8781370833098833657870) (lf 155653)) (node (lf 15100813465) (lf 837756401438113822) (lf 8781650085962545086532) (lf 15100813465)) (node (lf 139101174472861) (lf 8486258962213521129496) (lf 139101174472861) (lf 139101174472861)) (node (lf 12913288357382577569822) (lf 9298023806540972556346) (lf 12913288357382577569822) (lf 12913288357382577569822))) (node (node (lf 11342651529) (lf 3522857) (lf 103365099356196) (lf 11342651529)) (node (lf 97318121824393) (lf 131954482970668) (lf 97318121824393) (lf 97318121824393)) (node (lf 125908377247941) (lf 7084360458003596869660) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504007367) (lf 9298276031209849946212) (lf 15504007367) (lf 15504007367))) (node (node (lf 10671546515) (lf 3277149) (lf 7305793443383040573466) (lf 10671546515)) (node (lf 1071961176664227982) (lf 131954483085370) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7449731143) (lf 8486340030305348829214) (lf 7449731143) (lf 7449731143)) (node (lf 8855504637150434525356) (lf 8191147077034557440008) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 990895282853224588) (lf 837753102903230488) (lf 8707854084876131860516) (lf 990895282853224588)) (node (lf 3825541145) (lf 1117010364661170262) (lf 3825541145) (lf 3825541145)) (node (lf 16711868617) (lf 1080969475228434476) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 90169349013516) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1335431) (lf 3383707) (lf 129751902421006) (lf 1335431)) (node (lf 55528894341157) (lf 1116999920575774750) (lf 55528894341157) (lf 55528894341157)) (node (lf 4228341807) (lf 1008923974476415000) (lf 4228341807) (lf 4228341807)) (node (lf 9371954918370892693662) (lf 7822320312737077985344) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 9887652997285959254020) (lf 3473717) (lf 107763951239216) (lf 9887652997285959254020)) (node (lf 26941055082509) (lf 123156980391982) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 9371783744745506291740) (lf 1646665) (lf 1646665)) (node (lf 16175112393) (lf 6051171642093026263048) (lf 16175112393) (lf 16175112393))) (node (node (lf 10268893321) (lf 3506535) (lf 122056528871456) (lf 10268893321)) (node (lf 11879702697) (lf 1035933476740448320) (lf 11879702697) (lf 11879702697)) (node (lf 2752584) (lf 9298194927933650157598) (lf 2752584) (lf 2752584)) (node (lf 140203907735759) (lf 8707854069482969071624) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88521357615255) (lf 1116976279800709144) (lf 129754989428796) (lf 88521357615255)) (node (lf 1414164371881811994) (lf 138553498624124) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 1117010369560772760) (lf 1144037462198173740) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980599003) (lf 130851279847436) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 9463472261) (lf 3326223) (lf 8781532962685419290638) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 963862688562855976) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 9371810785588751483038) (lf 9150296715071022415900) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 64328745918533) (lf 1035951073020133448) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 11879440525) (lf 3375425) (lf 120959567364166) (lf 11879440525)) (node (lf 103915460010125) (lf 900818890849321012) (lf 103915460010125) (lf 103915460010125)) (node (lf 876623) (lf 1135030261869674524) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 120955406614536) (lf 7449976939) (lf 7449976939))) (node (node (lf 8043618172539944263818) (lf 3506547) (lf 8781641058972081029152) (lf 8043618172539944263818)) (node (lf 1482805) (lf 1026930679290298440) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 1080966176425066536) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 132507124990128) (lf 84671790792716) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7010483411371519295630) (lf 837755301926486044) (lf 130857722298476) (lf 7010483411371519295630)) (node (lf 33539064504365) (lf 1117019160754192486) (lf 33539064504365) (lf 33539064504365)) (node (lf 16846151899) (lf 9371846805035894243374) (lf 16846151899) (lf 16846151899)) (node (lf 114852565098911132447113276) (lf 8781532961585907662860) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13355786375) (lf 3440927) (lf 108861986488346) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 878297596391964716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 869299194305118384) (lf 1008900885000323100) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15906676901) (lf 131956429471830) (lf 15906676901) (lf 15906676901))) (node (node (lf 5570256915) (lf 3260753) (lf 7305649328194964455450) (lf 5570256915)) (node (lf 61027123585039) (lf 1144013270727770164) (lf 61027123585039) (lf 61027123585039)) (node (lf 1794187) (lf 9297915704756752678942) (lf 1794187) (lf 1794187)) (node (lf 1639370194860933164) (lf 7231862342004387381256) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10478164998020239958028) (lf 3408255) (lf 8707655926492527198244) (lf 10478164998020239958028)) (node (lf 1396149973103722518) (lf 1026937276360065108) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1540282755446259734) (lf 1135039058768003112) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 8121131093) (lf 6936669403027247153164) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805829789) (lf 131951865454620) (lf 8781650074967428808752) (lf 10805829789)) (node (lf 95509714830349899516968988) (lf 1144052853146370172) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 123709890928797) (lf 8486340042399976734772) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523735135) (lf 107761669537806) (lf 8523735135) (lf 8523735135))))) (node (node (node (node (lf 155655) (lf 211114689232960) (lf 7231862345302922264590) (lf 155655)) (node (lf 1335331) (lf 900806796221415454) (lf 8781641079862801956934) (lf 1335331)) (node (lf 139100905906333) (lf 1008905282778464280) (lf 139100905906333) (lf 139100905906333)) (node (lf 123710025162911) (lf 9371846811632964010042) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 1138699) (lf 3408175) (lf 122056797306916) (lf 1138699)) (node (lf 97318121808009) (lf 1135014320024813612) (lf 97318121808009) (lf 97318121808009)) (node (lf 8412670170696942895236) (lf 8486313007608072929308) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 5239505895649074839560) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7895918115861830975622) (lf 3277151) (lf 8707755000186771390490) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 1135014320964337722) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449731087) (lf 1080969474288910366) (lf 7449731087) (lf 7449731087)) (node (lf 1957999) (lf 8117414143935113560072) (lf 1957999) (lf 1957999))) (node (node (lf 18144022421519) (lf 900803497686532120) (lf 8781713118765142343716) (lf 18144022421519)) (node (lf 12416622761) (lf 1144031962425442390) (lf 12416622761) (lf 12416622761)) (node (lf 16711950549) (lf 9298059827641410191404) (lf 16711950549) (lf 16711950549)) (node (lf 206716307144760) (lf 7305649320498383061004) (lf 206716307144760) (lf 206716307144760)))) (node (node (node (lf 1597579) (lf 3326217) (lf 8117360104038119899150) (lf 1597579)) (node (lf 88255274414894044227608580) (lf 1144021518340046878) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8523341871) (lf 1135030261601239064) (lf 8523341871) (lf 8523341871)) (node (lf 15101321377) (lf 1080980471687053376) (lf 15101321377) (lf 15101321377))) (node (node (lf 7527046286980775231620) (lf 3408183) (lf 129754184122416) (lf 7527046286980775231620)) (node (lf 59926672416781) (lf 1035923581135798318) (lf 59926672416781) (lf 59926672416781)) (node (lf 4899512329) (lf 9298023790048298139676) (lf 4899512329) (lf 4899512329)) (node (lf 15369576617) (lf 7305550239107557474312) (lf 15369576617) (lf 15369576617))) (node (node (lf 12416393353) (lf 3244397) (lf 7305703374689027883040) (lf 12416393353)) (node (lf 16174686383) (lf 1116998270033264704) (lf 16174686383) (lf 16174686383)) (node (lf 5704933395) (lf 1080958479843557416) (lf 5704933395) (lf 5704933395)) (node (lf 140203773452463) (lf 5682236762817187397644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88521357582479) (lf 1143997877564981272) (lf 122058944790596) (lf 88521357582479)) (node (lf 138001528627387) (lf 1035953267949748324) (lf 138001528627387) (lf 138001528627387)) (node (lf 6376104027) (lf 1117024660526923820) (lf 6376104027) (lf 6376104027)) (node (lf 17114816699) (lf 8191147079233580695564) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 13221601413) (lf 3375385) (lf 8781541969884674048014) (lf 13221601413)) (node (lf 3154452519) (lf 1026927928699289640) (lf 3154452519) (lf 3154452519)) (node (lf 4362575921) (lf 6862945485923151052828) (lf 4362575921) (lf 4362575921)) (node (lf 13134604257418382426180) (lf 9371972920119112007752) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 10805682313) (lf 3178821) (lf 122060555403356) (lf 10805682313)) (node (lf 846773498580074636) (lf 963869285632622644) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695949) (lf 9298185919634883772444) (lf 1695949) (lf 1695949)) (node (lf 8255299691) (lf 5903651732698609958920) (lf 8255299691) (lf 8255299691))) (node (node (lf 18143888236557) (lf 3408249) (lf 103365099356196) (lf 18143888236557)) (node (lf 1387172460931514421) (lf 131954818244680) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 14295916741) (lf 1008922876038512680) (lf 14295916741) (lf 14295916741)) (node (lf 1007715) (lf 96766418878476) (lf 1007715) (lf 1007715))) (node (node (lf 8191210140627843072142) (lf 900805696709787676) (lf 8117450194722365145136) (lf 8191210140627843072142)) (node (lf 68723570860077) (lf 1144040758518464614) (lf 68723570860077) (lf 68723570860077)) (node (lf 9224371956933029675162) (lf 131956429144110) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 8781541968785162420236) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13355901063) (lf 3277089) (lf 90170691190816) (lf 13355901063)) (node (lf 31339370061861) (lf 864785695783780396) (lf 31339370061861) (lf 31339370061861)) (node (lf 869298094524989600) (lf 9371720694350722990108) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 134706081079493) (lf 1117018066946818148) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 14161240211) (lf 3391829) (lf 107762474844186) (lf 14161240211)) (node (lf 11142328850567594819598) (lf 900822189384204346) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 15906480325) (lf 1080958479172468766) (lf 15906480325) (lf 15906480325)) (node (lf 139104396091627) (lf 8781388844198808289288) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 103914386186381) (lf 3277185) (lf 8707709969688055742500) (lf 103914386186381)) (node (lf 1564839) (lf 1117009265149542484) (lf 1564839) (lf 1564839)) (node (lf 14967038151) (lf 6862999537914772619308) (lf 14967038151) (lf 14967038151)) (node (lf 8389566517) (lf 8191048000041778364428) (lf 8389566517) (lf 8389566517))) (node (node (lf 106113677910169) (lf 1134992877333479452) (lf 8781532987974186729532) (lf 106113677910169)) (node (lf 139101174472891) (lf 6420169582758764707864) (lf 139101174472891) (lf 139101174472891)) (node (lf 9298167940976811344076) (lf 1008911881727377460) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 14093884496544365527102) (lf 129751902421006) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 8707601871202370748430) (lf 77978150488493595035746308)) (node (lf 124255955353763) (lf 123155906650142) (lf 8707863122861712195676) (lf 124255955353763)) (node (lf 9298023808194401632412) (lf 9297969744653746339864) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 140202699612319) (lf 8486529196882861523002) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 1155211) (lf 3522863) (lf 1540156) (lf 1155211)) (node (lf 11342749833) (lf 837765197531136046) (lf 11342749833) (lf 11342749833)) (node (lf 98530627489893313900199942) (lf 7084387479601361141788) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15504023721) (lf 6936606350433440595976) (lf 15504023721) (lf 15504023721))) (node (node (lf 10330428900450345598984) (lf 3375461) (lf 6493992592248802672672) (lf 10330428900450345598984)) (node (lf 1369129474381430828) (lf 954868683447631936) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16040845519) (lf 9298122870339612098590) (lf 16040845519) (lf 16040845519)) (node (lf 13503584176538450182222) (lf 8191237149027105013768) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 52231030448159) (lf 963853892469833752) (lf 120958090969136) (lf 52231030448159)) (node (lf 12953526425) (lf 126458870718566) (lf 12953526425) (lf 12953526425)) (node (lf 16711852185) (lf 9150539918246993887276) (lf 16711852185) (lf 16711852185)) (node (lf 2056315) (lf 8781388846397831544844) (lf 2056315) (lf 2056315)))) (node (node (node (lf 7158066364012550996100) (lf 3260685) (lf 7231970431693979353102) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 878300894658461736) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575583) (lf 1144046256949018648) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 1117015865776078912) (lf 7181492323) (lf 7181492323))) (node (node (lf 9961593105863866925062) (lf 3522871) (lf 120958896275516) (lf 9961593105863866925062)) (node (lf 59927477723149) (lf 1116988374428614702) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646791) (lf 9371846795140289593372) (lf 1646791) (lf 1646791)) (node (lf 16711753897) (lf 84671522357256) (lf 16711753897) (lf 16711753897))) (node (node (lf 32437673631771) (lf 3162479) (lf 7231970441589584003104) (lf 32437673631771)) (node (lf 12953460909) (lf 1144019867797536832) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 6862972514117985091624) (lf 14698586323) (lf 14698586323)) (node (lf 8855513644349823500462) (lf 6493893502061884063756) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 122608365609119) (lf 756690508633669660) (lf 122059079008326) (lf 122608365609119)) (node (lf 1126004373065261210) (lf 1117018061242564708) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 6376087635) (lf 9372062976718496792620) (lf 6376087635) (lf 6376087635)) (node (lf 2072701) (lf 7305757406889440149516) (lf 2072701) (lf 2072701)))) (node (node (node (lf 2617319431) (lf 3490073) (lf 8707863079980758712334) (lf 2617319431)) (node (lf 11745435815) (lf 131954482937896) (lf 11745435815) (lf 11745435815)) (node (lf 4362477601) (lf 8486258964412544385052) (lf 4362477601) (lf 4362477601)) (node (lf 15906676963) (lf 9298276015816687157320) (lf 15906676963) (lf 15906676963))) (node (node (lf 792721504878035080) (lf 3342661) (lf 130856782774366) (lf 792721504878035080)) (node (lf 1062952877763625100) (lf 1026919680415924276) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1679499) (lf 1135039057962696732) (lf 1679499) (lf 1679499)) (node (lf 16040943843) (lf 7305604282303086018568) (lf 16040943843) (lf 16040943843))) (node (node (lf 51129237069837) (lf 3506553) (lf 122056797306916) (lf 51129237069837)) (node (lf 134702859460773) (lf 1135017066589290568) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416773) (lf 1026943871617892392) (lf 16443416773) (lf 16443416773)) (node (lf 2007267) (lf 120955675049996) (lf 2007267) (lf 2007267))) (node (node (lf 35736342749213) (lf 963856091493089308) (lf 8117459201921619902512) (lf 35736342749213)) (node (lf 68723839311925) (lf 138554572365948) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718556701) (lf 9150620984139798331438) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703836) (lf 8781650055176219508748) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 9740061028098481635332) (lf 3195173) (lf 107762877497376) (lf 9740061028098481635332)) (node (lf 10920724719606218145828) (lf 900827139401121836) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1630403) (lf 1008901984511967260) (lf 1630403) (lf 1630403)) (node (lf 9003074083391570215076) (lf 1135033564967960678) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2080579607) (lf 3539285) (lf 130852219371546) (lf 2080579607)) (node (lf 131403519221903) (lf 963872584167505978) (lf 131403519221903) (lf 131403519221903)) (node (lf 15906480269) (lf 7895990176750040891422) (lf 15906480269) (lf 15906480269)) (node (lf 132507057823917) (lf 108860778528776) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 121506840682637) (lf 878287699444989976) (lf 8191237164420267802660) (lf 121506840682637)) (node (lf 1515577) (lf 1144030862913814612) (lf 1515577) (lf 1515577)) (node (lf 999917328870719638) (lf 7084387488397454164012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980582645) (lf 6493974566855176880140) (lf 16980582645) (lf 16980582645))) (node (node (lf 123708011454623) (lf 756691608145297438) (lf 8781641074365243818044) (lf 123708011454623)) (node (lf 103916399599773) (lf 1008892088638734360) (lf 103916399599773) (lf 103916399599773)) (node (lf 9298154428528259072156) (lf 1080973873811882036) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 140204511707358) (lf 6936669404126758780942) (lf 140204511707358) (lf 140204511707358))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 107761669537806) (lf 1335429)) (node (lf 55528357404707) (lf 1035914785042776094) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362592315) (lf 9150422813661565763608) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918371161194702) (lf 9298194943326812946490) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 24740957888517) (lf 3326257) (lf 1818718) (lf 24740957888517)) (node (lf 12416524425) (lf 900815592314437678) (lf 12416524425) (lf 12416524425)) (node (lf 7896134315035445444742) (lf 8486340029205837201436) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16711999689) (lf 8190984947447971807240) (lf 16711999689) (lf 16711999689))) (node (node (lf 10330428900450345598984) (lf 3359079) (lf 96767761055776) (lf 10330428900450345598984)) (node (lf 106114751783085) (lf 123158188351552) (lf 106114751783085) (lf 106114751783085)) (node (lf 22549217352) (lf 1117015863494377502) (lf 22549217352) (lf 22549217352)) (node (lf 140203907735787) (lf 8191246156226359771144) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 52228882882575) (lf 1026927927625547800) (lf 107764756545596) (lf 52228882882575)) (node (lf 9150449853405299277976) (lf 16107962435) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16711753881) (lf 9150548925446248644652) (lf 16711753881) (lf 16711753881)) (node (lf 8523833403) (lf 108861046964236) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630585349) (lf 3211535) (lf 7305793436785970806798) (lf 4630585349)) (node (lf 6641602578041397330052) (lf 900812293779554344) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325179) (lf 6862900449926877265948) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 1117024661869101120) (lf 1876069) (lf 1876069))) (node (node (lf 13892837519) (lf 3473723) (lf 120959433146436) (lf 13892837519)) (node (lf 130304007577765) (lf 1144021519413788718) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490495625) (lf 1026943870812586012) (lf 13490495625) (lf 13490495625)) (node (lf 1117019166727536808) (lf 96766150443016) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 102815008792731) (lf 3342703) (lf 8191237162221244547104) (lf 102815008792731)) (node (lf 132504104607913) (lf 963880284506996808) (lf 132504104607913) (lf 132504104607913)) (node (lf 8043744303020015894674) (lf 7084360464600666636328) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194349) (lf 8117206980551277395980) (lf 16175194349) (lf 16175194349))) (node (node (lf 122606218076303) (lf 783712106397941788) (lf 129757136912476) (lf 122606218076303)) (node (lf 35738222026805) (lf 1144039659006836836) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853203) (lf 9150422825756193669166) (lf 14832853203) (lf 14832853203)) (node (lf 8389501021) (lf 7305793435686459179020) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 4764852231) (lf 3391773) (lf 1261594) (lf 4764852231)) (node (lf 15503515811) (lf 1135014319756378152) (lf 15503515811) (lf 15503515811)) (node (lf 106115691323553) (lf 9371702679952213475356) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497681061) (lf 1135030265627770964) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 96767761825928) (lf 3195211) (lf 6936696432321592819738) (lf 96767761825928)) (node (lf 61026184060967) (lf 131954483036212) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695883) (lf 6641584558137745408030) (lf 1695883) (lf 1695883)) (node (lf 59930565189677) (lf 8781370829800298774536) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 51131384602653) (lf 3416479) (lf 7231916400593078714404) (lf 51131384602653)) (node (lf 134152768102564) (lf 963886881576763476) (lf 134152768102564) (lf 134152768102564)) (node (lf 52232641372183) (lf 1135030262674980904) (lf 52232641372183) (lf 52232641372183)) (node (lf 137455329886418) (lf 5903651734897633214476) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 1297054836638056472) (lf 1026906486276390940) (lf 8191345257408394657840) (lf 1297054836638056472)) (node (lf 33538661785629) (lf 1135043454868357240) (lf 33538661785629) (lf 33538661785629)) (node (lf 12839492372788973043740) (lf 7084387492795500675124) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1139544861982818492) (lf 90169483231246) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 11342520455) (lf 3408169) (lf 129753110380576) (lf 11342520455)) (node (lf 10920724719606218129416) (lf 123158389948460) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 55531042054213) (lf 9150368772665060474908) (lf 55531042054213) (lf 55531042054213)) (node (lf 1612349146651181094) (lf 1135043460572610680) (lf 1612349146651181094) (lf 1612349146651181094))) (node (node (lf 2080563207) (lf 3473751) (lf 8191147086930162090010) (lf 2080563207)) (node (lf 1071961176731410598) (lf 1026927929907249210) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 778319) (lf 9150395795362336374814) (lf 778319) (lf 778319)) (node (lf 139104127590573) (lf 130851011411976) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 990879889489084556) (lf 774702708119928856) (lf 8191246171619522560036) (lf 990879889489084556)) (node (lf 8120639541) (lf 1026938372113596502) (lf 8120639541) (lf 8120639541)) (node (lf 14430150809) (lf 9297996777246626889772) (lf 14430150809) (lf 14430150809)) (node (lf 16980549861) (lf 8117288045344570212364) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953329821) (lf 783713205909569566) (lf 8191345268403510935620) (lf 12953329821)) (node (lf 106115557138589) (lf 9297861658262689251352) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364451359) (lf 9150620987438333214772) (lf 69825364451359) (lf 69825364451359)) (node (lf 1148555359906676926) (lf 87970459942926) (lf 1148555359906676926) (lf 1148555359906676926)))))) (node (node (node (node (node (lf 286725) (lf 211114689265784) (lf 90169483231246) (lf 286725)) (node (lf 123708011454617) (lf 878304192522305566) (lf 8781713136357328388164) (lf 123708011454617)) (node (lf 103915996946589) (lf 6862972505321892069400) (lf 103915996946589) (lf 103915996946589)) (node (lf 12913288357382309134366) (lf 8412616119798322495546) (lf 12913288357382309134366) (lf 12913288357382309134366))) (node (node (lf 13490135177) (lf 3375405) (lf 107763145932836) (lf 13490135177)) (node (lf 11879653543) (lf 1116987274916986924) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172896167502018) (lf 7896017197248293535772) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911047) (lf 1135043461646352504) (lf 16040911047) (lf 16040911047))) (node (node (lf 14429642899) (lf 3293533) (lf 8191237158922709663770) (lf 14429642899)) (node (lf 1450033) (lf 1116994971498381370) (lf 1450033) (lf 1450033)) (node (lf 5302181903) (lf 9150422816960100646942) (lf 5302181903) (lf 5302181903)) (node (lf 9298240007368015970476) (lf 8707655911099364409352) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1302559) (lf 878304192119652376) (lf 8781641061171104284708) (lf 1302559)) (node (lf 8120639529) (lf 1117010368419266646) (lf 8120639529) (lf 8120639529)) (node (lf 14430052505) (lf 9298023798844391161900) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 6493992581253686394892) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1597575) (lf 3178761) (lf 130851414065166) (lf 1597575)) (node (lf 88255274414894044227608610) (lf 1134993976845107230) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 1026943870544150552) (lf 4228341791) (lf 4228341791)) (node (lf 9371950412022486253726) (lf 1008916280579260480) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 11610988677) (lf 3506485) (lf 108863462883376) (lf 11610988677)) (node (lf 59926672416805) (lf 123158389964846) (lf 59926672416805) (lf 59926672416805)) (node (lf 4899528773) (lf 7379562406379015110684) (lf 4899528773) (lf 4899528773)) (node (lf 16175112361) (lf 78074452492296) (lf 16175112361) (lf 16175112361))) (node (node (lf 101715631349897) (lf 3539303) (lf 129753110380576) (lf 101715631349897)) (node (lf 132503030849705) (lf 1035935129564659776) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 1144046257351671838) (lf 1728595) (lf 1728595)) (node (lf 140203907735727) (lf 8781641045777941495816) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 88521357615247) (lf 1116999920173121560) (lf 130854501072956) (lf 88521357615247)) (node (lf 1414197357364871227) (lf 138553499082876) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 1117015867253129368) (lf 9150611975841031946284) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16980598971) (lf 7231916387398939181068) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074084997) (lf 3358995) (lf 8117459183229922230286) (lf 11074084997)) (node (lf 8412526040113757855876) (lf 123156577738792) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1581121) (lf 9297870667660967264284) (lf 1581121) (lf 1581121)) (node (lf 64328745918501) (lf 131956429357128) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 10805698697) (lf 3408193) (lf 122059079008326) (lf 10805698697)) (node (lf 130304812884133) (lf 900827139937992756) (lf 130304812884133) (lf 130304812884133)) (node (lf 647179) (lf 1144037461124431900) (lf 647179) (lf 647179)) (node (lf 7315742819) (lf 122054918258696) (lf 7315742819) (lf 7315742819))) (node (node (lf 8043618171440365453450) (lf 3539315) (lf 8707863089876363362336) (lf 8043618171440365453450)) (node (lf 64325255864357) (lf 1035937874786959432) (lf 64325255864357) (lf 64325255864357)) (node (lf 1531287651155091538) (lf 9150422822457658785832) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 1007733) (lf 87970325725196) (lf 1007733) (lf 1007733))) (node (node (lf 8191075032088930599054) (lf 878304192388087836) (lf 7231970450385677025328) (lf 8191075032088930599054)) (node (lf 33539064504349) (lf 1117019164512288870) (lf 33539064504349) (lf 33539064504349)) (node (lf 14967070875) (lf 1008922876441165870) (lf 14967070875) (lf 14967070875)) (node (lf 139105067180253) (lf 8117459182130410602508) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 10134610055) (lf 3490079) (lf 120956614574106) (lf 10134610055)) (node (lf 1384489) (lf 810742500255236140) (lf 1384489) (lf 1384489)) (node (lf 869299194305118368) (lf 1080958479038251036) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16443547845) (lf 1135030265761988694) (lf 16443547845) (lf 16443547845))) (node (node (lf 1234031379621265427) (lf 3293521) (lf 8191093043734633545754) (lf 1234031379621265427)) (node (lf 11142112670088899641358) (lf 1144021519816441908) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1925259) (lf 9371702681051725103134) (lf 1925259) (lf 1925259)) (node (lf 1639378441399517228) (lf 7305649318299359805448) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 88521223397517) (lf 3441023) (lf 8781442902787499622436) (lf 88521223397517)) (node (lf 1564857) (lf 1035944475614822484) (lf 1564857) (lf 1564857)) (node (lf 14967038163) (lf 1144046258022760488) (lf 14967038163) (lf 14967038163)) (node (lf 8121131061) (lf 7231817308207136849932) (lf 8121131061) (lf 8121131061))) (node (node (lf 106113677910173) (lf 131954482839580) (lf 8781713125362212110384) (lf 106113677910173)) (node (lf 106115557187765) (lf 1144052856904466556) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218701) (lf 1080966177230372916) (lf 139103322218701) (lf 139103322218701)) (node (lf 8523735103) (lf 108861181181966) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 286727) (lf 211114555015232) (lf 7305649321597894688782) (lf 286727)) (node (lf 1306097770557636643) (lf 954849991749959710) (lf 8707863110767084290118) (lf 1306097770557636643)) (node (lf 7084401006900703232156) (lf 8412526029114077249560) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 140202833862863) (lf 1035951072080609338) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 106507) (lf 3440943) (lf 129753378816036) (lf 106507)) (node (lf 11879653541) (lf 1144008872681259052) (lf 11879653541) (lf 11879653541)) (node (lf 8412670172895966150788) (lf 1080962877084827676) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1071983720075411622) (lf 76974940848136) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1253401) (lf 3318163) (lf 8191345245313766752282) (lf 1253401)) (node (lf 35737416605737) (lf 1144021520219095098) (lf 35737416605737) (lf 35737416605737)) (node (lf 14966972615) (lf 9298023791147809767454) (lf 14966972615) (lf 14966972615)) (node (lf 61030076833839) (lf 8781496930589865377800) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 52229017165847) (lf 900827138058944536) (lf 103365904662576) (lf 52229017165847)) (node (lf 12416622745) (lf 1144031966183538774) (lf 12416622745) (lf 12416622745)) (node (lf 15101239449) (lf 9371846803936382615596) (lf 15101239449) (lf 15101239449)) (node (lf 2040053) (lf 8117306059743079727116) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1335443) (lf 3178765) (lf 8191147080333092323342) (lf 1335443)) (node (lf 99517145063587) (lf 878296496611885096) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341855) (lf 8486529178191163850776) (lf 8523341855) (lf 8523341855)) (node (lf 15101304993) (lf 9298113881832055013440) (lf 15101304993) (lf 15101304993))) (node (node (lf 1171471) (lf 3424567) (lf 130853695766576) (lf 1171471)) (node (lf 33538124849165) (lf 1035935128356700206) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512069) (lf 1008916278163341340) (lf 13490512069) (lf 13490512069)) (node (lf 16712081609) (lf 8117206978352254140424) (lf 16712081609) (lf 16712081609))) (node (node (lf 828750302635278472) (lf 3260781) (lf 8117360113933724549152) (lf 828750302635278472)) (node (lf 106114751766697) (lf 1116999922857476160) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107619411) (lf 9297933724652820332584) (lf 6107619411) (lf 6107619411)) (node (lf 140203773255855) (lf 5903597691702104670220) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 122606352326807) (lf 1144021517937393688) (lf 129755526299716) (lf 122606352326807)) (node (lf 138001394393243) (lf 1035953271707844708) (lf 138001394393243) (lf 138001394393243)) (node (lf 6241869907) (lf 1135039059036438572) (lf 6241869907) (lf 6241869907)) (node (lf 16846250171) (lf 8707655913298387664908) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13221798021) (lf 3408153) (lf 8191345238716696985614) (lf 13221798021)) (node (lf 6912548903) (lf 1035920282600914984) (lf 6912548903) (lf 6912548903)) (node (lf 4362575905) (lf 7895963154052764991516) (lf 4362575905) (lf 4362575905)) (node (lf 13134604257418382426148) (lf 9371981927318366765128) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 11879424137) (lf 3195205) (lf 129757136912476) (lf 11879424137)) (node (lf 1062952877965025444) (lf 963877534721294388) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1679555) (lf 9150620974244193681436) (lf 1679555) (lf 1679555)) (node (lf 16040960235) (lf 6051225685288554807304) (lf 16040960235) (lf 16040960235))) (node (node (lf 33537319477275) (lf 3424633) (lf 107763145932836) (lf 33537319477275)) (node (lf 1387172460663054372) (lf 131954818703432) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 121510330785989) (lf 1080980470076440616) (lf 121510330785989) (lf 121510330785989)) (node (lf 811091) (lf 103363488743436) (lf 811091) (lf 811091))) (node (node (lf 8191210140077751713934) (lf 900827138327379996) (lf 8191237171017337569328) (lf 8191210140077751713934)) (node (lf 68723570860061) (lf 1144040762276560998) (lf 68723570860061) (lf 68723570860061)) (node (lf 1810525) (lf 1135030263077634094) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 8191345237617185357836) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 13356032135) (lf 3293473) (lf 1310752) (lf 13356032135)) (node (lf 26940786647049) (lf 878307491996762156) (lf 26940786647049) (lf 26940786647049)) (node (lf 565315) (lf 6641611578635998052380) (lf 565315) (lf 565315)) (node (lf 134706081079461) (lf 1135032465456332900) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 115459056910483) (lf 3424597) (lf 108861986488346) (lf 115459056910483)) (node (lf 131403519221927) (lf 900827140340645946) (lf 131403519221927) (lf 131403519221927)) (node (lf 13758931085) (lf 9150359766565317345310) (lf 13758931085) (lf 13758931085)) (node (lf 139104127639781) (lf 96766150443016) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 121506572230797) (lf 3309953) (lf 8781496945983028166692) (lf 121506572230797)) (node (lf 1564823) (lf 1117009268907638868) (lf 1564823) (lf 1564823)) (node (lf 14967038103) (lf 7084360466799689891884) (lf 14967038103) (lf 14967038103)) (node (lf 7852564565) (lf 8781343810401557757964) (lf 7852564565) (lf 7852564565))) (node (node (lf 123705863954585) (lf 1135014318951071772) (lf 8117459208518689669180) (lf 123705863954585)) (node (lf 103916399665325) (lf 6641530511643681980440) (lf 103916399665325) (lf 103916399665325)) (node (lf 8265136760400524181660) (lf 1080969475765305396) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 140204578824415) (lf 130851414065166) (lf 140204578824415) (lf 140204578824415))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 8781388847497343172622) (lf 1106053)) (node (lf 1351717) (lf 123158389833758) (lf 8781650099156684619868) (lf 1351717)) (node (lf 9298010295745849426076) (lf 7896044216647034552344) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140202699579599) (lf 9150611983537613340730) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1171595) (lf 3178801) (lf 1605700) (lf 1171595)) (node (lf 101716705222793) (lf 878304193596047406) (lf 101716705222793) (lf 101716705222793)) (node (lf 98531217785703672605851654) (lf 7379535384781250838556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712081639) (lf 7231754255613330292744) (lf 16712081639) (lf 16712081639))) (node (node (lf 1261025489527685128) (lf 3391845) (lf 8117306070738196004896) (lf 1261025489527685128)) (node (lf 1369129474381430824) (lf 954870336271843392) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14966972559) (lf 1026943870946803742) (lf 14966972559) (lf 14966972559)) (node (lf 13503516619794991923246) (lf 8707745983091911983112) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 17044242358287) (lf 123155503996952) (lf 122057602613296) (lf 17044242358287)) (node (lf 16711688377) (lf 126458871177318) (lf 16711688377) (lf 16711688377)) (node (lf 16711950537) (lf 9298113870836938735660) (lf 16711950537) (lf 16711950537)) (node (lf 8523849851) (lf 96766418878476) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1089541) (lf 3293453) (lf 7305757407988951777294) (lf 1089541)) (node (lf 125906229469349) (lf 837761898996252712) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114341567) (lf 6198817663272125448220) (lf 17114341567) (lf 17114341567)) (node (lf 15504023779) (lf 1135030264285593664) (lf 15504023779) (lf 15504023779))) (node (node (lf 9961593105864873598986) (lf 3359035) (lf 122058407919676) (lf 9961593105864873598986)) (node (lf 11068316686594672459788) (lf 1116999921649516590) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 13490512009) (lf 1008922875233206300) (lf 13490512009) (lf 13490512009)) (node (lf 1117024664420122824) (lf 87970057289736) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 50029859659795) (lf 3211631) (lf 7305757417884556427296) (lf 50029859659795)) (node (lf 132504104607917) (lf 1144021520621748288) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 1008901985317273640) (lf 14295916691) (lf 14295916691)) (node (lf 9372026984762365821102) (lf 6936615359831718608908) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 87421577519247) (lf 878294296783290396) (lf 129755660517446) (lf 87421577519247)) (node (lf 137451571470490) (lf 1117018065000661092) (lf 137451571470490) (lf 137451571470490)) (node (lf 8255168603) (lf 9372080991117006307372) (lf 8255168603) (lf 8255168603)) (node (lf 8389615725) (lf 8117414146134136815628) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 4764803079) (lf 3522841) (lf 8781650056275731136526) (lf 4764803079)) (node (lf 11342766215) (lf 1116985075893731368) (lf 11342766215) (lf 11342766215)) (node (lf 96716463925156082222497824) (lf 1080956280014962716) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 15369789637) (lf 9372081006510169096264) (lf 15369789637) (lf 15369789637))) (node (node (lf 87970460827784) (lf 3162439) (lf 130857722298476) (lf 87970460827784)) (node (lf 8707709976289488437388) (lf 1026927929504596020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1695939) (lf 1144046257217454108) (lf 1695939) (lf 1695939)) (node (lf 16846282987) (lf 8117261021547782684680) (lf 16846282987) (lf 16846282987))) (node (node (lf 51131384569883) (lf 3539321) (lf 129753378816036) (lf 51131384569883)) (node (lf 103366442524836) (lf 1135017070347386952) (lf 103366442524836) (lf 103366442524836)) (node (lf 134705007206597) (lf 1035951070872649768) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007251) (lf 122055186694156) (lf 2007251) (lf 2007251))) (node (node (lf 35736342749209) (lf 963877533110681628) (lf 8191246178216592326704) (lf 35736342749209)) (node (lf 35738221912093) (lf 138554572824700) (lf 35738221912093) (lf 35738221912093)) (node (lf 1567320846287716436) (lf 9298194936729743179822) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1139548161054703804) (lf 8781713105571002810380) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 9740205143286557491204) (lf 3227941) (lf 108862389141536) (lf 9740205143286557491204)) (node (lf 10920688686960707141640) (lf 954870334929666092) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1728707) (lf 8412499009715336232988) (lf 1728707) (lf 1728707)) (node (lf 1892455) (lf 136355549806712) (lf 1892455) (lf 1892455))) (node (node (lf 5838675991) (lf 3359063) (lf 7231916395095520575514) (lf 5838675991)) (node (lf 131403384938639) (lf 123157785698362) (lf 131403384938639) (lf 131403384938639)) (node (lf 1062970472097415308) (lf 6862999530218191224862) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104396091565) (lf 120955406614536) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 121508719763613) (lf 711652313336627224) (lf 8707745998485074772004) (lf 121508719763613)) (node (lf 4362543157) (lf 1144030866671910996) (lf 4362543157) (lf 4362543157)) (node (lf 15101255893) (lf 7822257251347178405932) (lf 15101255893) (lf 15101255893)) (node (lf 16712114405) (lf 6936696424625011425292) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805813401) (lf 878294296917508126) (lf 8117459212916736180292) (lf 10805813401)) (node (lf 139100906021037) (lf 8412417942723020161048) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976408625308) (lf 9371846808334429126708) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 140204511707326) (lf 7231817309306648477710) (lf 140204511707326) (lf 140204511707326))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 108861181181966) (lf 1597573)) (node (lf 29140078370853) (lf 1035935127282958366) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362592303) (lf 7379562404179991855128) (lf 4362592303) (lf 4362592303)) (node (lf 8265145767599913156766) (lf 1117024661466447930) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1206980094170578948) (lf 3375413) (lf 1933420) (lf 1206980094170578948)) (node (lf 6789194545579406164104) (lf 900827139535339566) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8486430125394151096454) (lf 1080966175619760156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711999657) (lf 8781280757807751200776) (lf 16711999657) (lf 16711999657))) (node (node (lf 1261038684137005064) (lf 3408231) (lf 107762877497376) (lf 1261038684137005064)) (node (lf 11879702701) (lf 123158390112320) (lf 11879702701) (lf 11879702701)) (node (lf 22549217352) (lf 1135030262003892254) (lf 22549217352) (lf 22549217352)) (node (lf 140203907735783) (lf 8707754990291166740488) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 52231030431759) (lf 1035911486507892760) (lf 108864268189756) (lf 52231030431759)) (node (lf 1531963) (lf 16107962563) (lf 1531963) (lf 1531963)) (node (lf 1117015867253227720) (lf 131956429127724) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8255266875) (lf 120955675049996) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 2483134469) (lf 3244303) (lf 8117450176030667472910) (lf 2483134469)) (node (lf 8412526040113757855906) (lf 900827139132686376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819226783) (lf 7895918118056491204636) (lf 12819226783) (lf 12819226783)) (node (lf 59930162520133) (lf 1135039060378615872) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 7600842271574514024582) (lf 3506491) (lf 122058944790596) (lf 7600842271574514024582)) (node (lf 103915728511117) (lf 878304193998700596) (lf 103915728511117) (lf 103915728511117)) (node (lf 13490495625) (lf 1035951070067343388) (lf 13490495625) (lf 13490495625)) (node (lf 1117024664419893416) (lf 103363220307976) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 120407194820755) (lf 3482023) (lf 8781532972581023940640) (lf 120407194820755)) (node (lf 16174686377) (lf 123158725222472) (lf 16174686377) (lf 16174686377)) (node (lf 1744981) (lf 8486313014205142695976) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 8190993956846249820172) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 122608365592731) (lf 878297595318222876) (lf 130856648556636) (lf 122608365592731)) (node (lf 35738222026797) (lf 1144039662764933220) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846135515) (lf 1008911881324724270) (lf 16846135515) (lf 16846135515)) (node (lf 8389500989) (lf 8117450174931155845132) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 9597689991) (lf 3490077) (lf 96767358402586) (lf 9597689991)) (node (lf 11745419399) (lf 1144006673658003496) (lf 11745419399) (lf 11745419399)) (node (lf 106115557171377) (lf 6641602571436743295004) (lf 106115557171377) (lf 106115557171377)) (node (lf 125909316706469) (lf 9298185950421209350228) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 96767761809544) (lf 3178833) (lf 8117288053041151606810) (lf 96767761809544)) (node (lf 34637904994319) (lf 1116999922052169780) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794243) (lf 6862945487022662680606) (lf 1794243) (lf 1794243)) (node (lf 68726792478765) (lf 90169080578056) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 51131384569869) (lf 3539325) (lf 7305703376888051138596) (lf 51131384569869)) (node (lf 134153036538020) (lf 123159530528852) (lf 134153036538020) (lf 134153036538020)) (node (lf 1540282755446358086) (lf 1144037461929738280) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 2007157) (lf 6051225687487578062860) (lf 2007157) (lf 2007157))) (node (node (lf 1297071879269629980) (lf 1026927927893983260) (lf 8707854091473201627184) (lf 1297071879269629980)) (node (lf 68723570810925) (lf 1135043458626453624) (lf 68723570810925) (lf 68723570810925)) (node (lf 1567320846287667228) (lf 7379535397975390371892) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 2089087) (lf 1163278) (lf 2089087) (lf 2089087)))) (node (node (node (lf 92919001325703) (lf 3424553) (lf 130852622024736) (lf 92919001325703)) (node (lf 97318121824421) (lf 1026915282369413164) (lf 97318121824421) (lf 97318121824421)) (node (lf 11953868501719538221060) (lf 9297942725255005323292) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1612345298024710182) (lf 1144050659827368056) (lf 1612345298024710182) (lf 1612345298024710182))) (node (node (lf 5838725143) (lf 3490135) (lf 7305757414586021543962) (lf 5838725143)) (node (lf 1071953480082833550) (lf 1035930178205564986) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 909391) (lf 7379535385880762466334) (lf 909391) (lf 909391)) (node (lf 139104127393965) (lf 7231916385199915925512) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 990895282853224602) (lf 783709907374686232) (lf 8707755005684329529380) (lf 990895282853224602)) (node (lf 4362543145) (lf 1026938375871692886) (lf 4362543145) (lf 4362543145)) (node (lf 15101255881) (lf 9371783753541599313964) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 8191075021639542636556) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100813469) (lf 878297595452440606) (lf 8707854102468317904964) (lf 15100813469)) (node (lf 139101174472885) (lf 1008893188150378520) (lf 139101174472885) (lf 139101174472885)) (node (lf 69825364418591) (lf 1144046258828066868) (lf 69825364418591) (lf 69825364418591)) (node (lf 8523849849) (lf 6936696425724523053070) (lf 8523849849) (lf 8523849849)))))))
set_option maxRecDepth 524288 in
private def p41457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e251ec099012a3ad475b814d1d1d0c069488bc1060228f252bc35b048529164108854948304941b94a3d860e13740108ab514622ac43a186a30d2e1abc24f8aad06720d0451e837f153128f655486331462093c54e84d5003200b4245802b00420904531822104ea21ec412891d0cfe124c5518589011625fc039927e86034a441838099012e02541808a5717a2093451e8b5109821a945da83390682035c5438b2d03a208841bf841f04ea21fc40e88c908ae0eec1ec83bf17ba34f458341cf8c32073a51eca5709ba008400c84a5147a11ec5208691093e2f142568ac501160934183809906720d045438b2d06fe09ec43d8825116e24749438b8509261a0433f87130e9a2f8491d929d160d290651e84a514ae00ac0108019176a11f45b6833904822a1c1108a41011626940398ede9483163c5d04a3d894a137426a802d0042006451e849f0d22122c19c8bb514ae00ac00c8a40947b12943a184d5005a00645228691178a4a24244866b147949ee3d6875c947b28f404a8f4b24f64a6e8a882b3236d49ee25280210032124c2558b8524f615f40455289894a008400c91a90956124c7798b8501164a1e2c18ba0948b129452b84d5005a00ac00c848b176a0ce4520c241150e08848a74a3d86722a1a180d29109ba1354016802100324a1c35186970d5e122c24f8301149e292c51e92890b121654522929b14814a2651e80210032022c5628b3b895a12ac8d44ac59de6129c77a43018042137494892870d5e1a5c24f84d5003200b4351848b060e09341808ac501163bcc77a84a7131a0e1413d8881103e214c59f8097012a160459d80f7023a074406b4ac58602093401084dd0d5e1a5c24f84d5003200b4351848b060e16242ca859b158a0d04944837f04f621ec412891d17222e54319867f09262de2944cb2516422c6494d8b14958b1abc59f4301849a1abc34b86a30e861e3c3c98ac5251216242ca859b167e01c418384e509aa025c04a802b00320ce41a080d7048207440fb85ef06ba29fc180837906fe2b02180c24d060209d253fca7f0442087c56a4a7f94fe088c53352af96420884536430190f621fc412881d123a23249578b2516422c643198300a55f107c22b83bb06ae1f7453d83d107b22b82944c307131a266c4cf863306720d044be898904420dfc13a887b104a2474255867e958b01c41268307012e02540158019070a01cc5a183390682035c1208a7316220744110841f04ea21fc40e88c908ae0eec1e8835915894a1e52992af250e4a22959c4430ff54ac64268118a55f294c1268307004200649438b9b0b362684045838504f6220440f8853012e025406b92ad83a2047a955c09500560064121824108120b4a954c49308fa472a953c095254b452c8cc82b31f2d4a8e15a918ea543109494fc79b074d4a763d69232a533025c04a9298a537124c23e91a897832f04948529980e2036294bc4c101154a4e04b809525260362948c097012a4a160108019250a4a4494ac08b252704a406d5291812e025406c5285812e025426080d89e2b24744b1884c97833c54386874114a62f449428bc125132d34039928913414a3e3d087f897830c1c34e86a90b3a2f045d889a1049e0e1490e891d063e2094541887b251b088413a52858e82294c183870d250a2d3434e86a90b3a2f045d889a1049e0e1490e827b251724744b1887aa50b1d0452983070e1a4a143498bc1049e0ca4594837f04f621ec412891d0d02124c5c0858117354a16252874100420064942808b2513166c5cd528597362ec426a84a5003200b4245858d16d211f47794f1589ca137426a8097005a008400c82ff251212949428261060a110421f832d14a62f445ec8a210d26122c5d88b9b0b3616342c0808b13422da45c0862700e611f42ff8f14a513025c17f832d17a22d34943c59717354a1604b82ff060e0cb45298bd11782093c1948b2906fe2e6c2cd858d0b0226845b48b8100e603dc249852904f6158c43d928392c623da940c7a10fed49fe04a927d24f749ec76f527d9d2e129c74c527b85663bea180c4930cfd0bfe17f836d060149e61088264a4ef17040a14e87835206941b947dd8fba1d4c3ed4d3d8f4e0eda236c38306fa34f2234c46d06ce11a271ece3d1d0e20047445275886e1fe2939c56d093924b649688d192922342938c36d08c948b6026922ca4df0bac1b2888f24db2544457449f88ea127a448c93f112149ae01f82a5014249a618992679062256c44c4819814220cc40c88d10901499641a926392722412930c46f0c92010c240525f8d9e13a243cc90f10f149762e1875ca4b70b8405a52598b8e13a243bc03f10ee028604780a0a4af010c13784a924ab015c03c40b5812202d2929c39508d549462b0875111f2493e4ae894091af256446b524d86ca227c925c9631155492601980250d0e127a923c05d0169491622187a1246d490e417924192b220ea090c12106e548fe4ac8858a47b24c4487883690ef08a4419894910ed48ee20e83bf074d48e62948560a46f18443fc523584b20dca1d2c3bf074948ce21e83b8a46310f43d683b4a45f146405f522d89de122a915c72d2453098434741038aea040c2d452278c66193a912c1f70309488e1bb822507a20d2a910c299050e0dca90fc41d083e36f290ec6330cf9304e1bb83811825) (q (ReplayFast.packedGroup 6 0x27b2429d35b039e214a9aec1d103ae4d24513535b812e0924127824d17922ae498ec71f08820c1213ec87f0602025c4028761147226241c3878d12aa208442a935904fa0c1c184931d15314d6604b809500e201cc588857f01ae2c640e892af81ee046213ec3870f1a254c40f8881262e09f412792af164b1a445925317870e4c5a9abc93f11014d5604b832126394a1604b809506724a129a9ca6d100a2a2a9a8c097012a08249a892eb15614d4604b832908d60da417d534f90fe082404c8097012a036c1a0817d154627929a6c3a726974c0445b53498132025c30881c6a68f02649a2c7ad07714d0e5d28972938b27149a0caa3138127161c48767154626f44e289b1049a109407a933f86ca22ac980c82525cf252c3c64ba584122a8a5bcc0f701ea284a4cbc095066e265c1694a158ece1e324cbc0950056006419b86f504860b3243fc301012a00ac00c887f16f2291c4cb8a7b070e4cfc50a92e725e62e6c21b9339066e2a941268ba505a60b3423286f50716090a5d2cba50ec24bcc1dd83fb07d22b4457b8425249a0d32973ca7b267e291c01580190f422e6c37b87db0faa4c04973877d15a227641218b9104464ca299fd33b17524c945cd840317131bdc3ee41cf81ee03d45c481cf144d4cf63bf93378e7a1f52995c73d0fb92de61808b79264a2ea41808b7925e621fc3d08a47132e2c745cd830f070e4bec56887810fb21f541dd83f308161bcc57b89d9172210740ec876326554cbe4a8894ea5f70f4497c52d18886159c30f4b7986024cbc523887f25a20eec97d933b07fa0e2c99b89d8942b03dc07a8b79039e285299dcba90ffe2e9299bcb9b266e291a99cc09706564c7299bc437012e4cc42319335263a2a9299ac099012a0c248ca90e902aa3e5a999c02b00421c7c3938264a6630d04235532f90fe4b44150802b003210141ff823d148e2764568821f26514cb63c687490cf94ca604c80952116416c0aa8f48a6471c1498dc77d0fb14b4696881fd25c62bdc04c89d907962e6c1a0931b071643ae2328435142a04d4875531b948e0a840158019047a2b4410f9084a5a311a41a08b9a90ff21fc26a84e50bda17bc96892e7012a4c6c53d52e7881a29ea968c3010f1621fc2d184d509ca17bc04c809525a205ec97383bb26454b4626a84e50bde4b440fe9324a5a3026426a84e50bda4b4469e81d1148e2d7c5d48af7070e1d940e78a15084e4ca458e830f077e4cae22b88c9103a253c3c6532989aa13940fe85eea64f047498cca4512a94aae4bc898314ce2612953c3c517bb08948424a67878a4be243fc3010a96154c43f931902ee4bf43e587d314ce082c99292ab06024c943c5802b0042291c58e8ba9061e110c3fc8b9b0fee1c7c393826517ba0e741a88741254d4c964018b1ca5570c043c5809514f62ea40e78b9b0b4e0ce416886a52555299e1dd830107fe100c9928a6706fa4c22992c30126474bec523531d8e4e0bfa98cd319263a4c3499192e381324b8a991c2a10056006411e8a4715ee2b44990c21f078a421298ec09925e617ac69e820b163a4c744018b9b17521e8422187d70e7e1fda98fc73d0fed4c765238b1d15ee428e18783bf21454c6604a8a7b26324bcc98dcb9b06724c2a98cc095005600649868335059a0b4c12186f517354c5e13d93158f1a4c4e440893f12a54c361c5835aa6171bdc169487f89ca135404c809510fe05ec2f98d3d261a4c2a988c97d066e2682985c099012a05ec56889d915ee0f1c9858f4f029a4182986c0991a7a02540bd809706b60d9c1b5838b038a265c4ec8af7163a28540ec83c126194c3e37987d6a61b04d486e530b813202547a3905902a641ca43fd2fd0bd61f2c3e98a4707760e1c43f930115a24c263b3834d260f228440d9305929a1e32980c40914f521fe1c383bb05424c041ff83f3132e2bdc58e89d91006076420e830f17362ea422b88c90eba207443f930506ba4a9c1b387410fed4c161c3802b0032085c1208637172a093c13a5303826a4362980c3bb25f54bfe889912705663dca97ec3bb09ca13542f992f3080229ec52383fd25f72b4497cc3870ece087c97bc78d06964bd6966894ca5e72e944028b1ca5e3087c8364aa9888607120e5c4350389071e0e3836f03952a8e04c809515462aa20e7c443039d4bbe830815521694bb63c087d8a5d70d0406d4aa9813202549754aa395462aa2975caa320cd4ba621b846aa5cf139426a8099012a05f40bd840b0bd94b9604b809503ee035a95ec457257a0472428c95110a14b8e21883b0a5c31e1c1ff85e30fb14b7e10b835c839f026404b8109039d4b761c5878707fe0d6a96dc8fd25b324fc49152d7a59e046296ac95d109d4b4e941884ca5a3139426a81770bdd4b3e42792cd92ba2282965c7ad0ff14b2641288ab06c94b1e4b1891c956b00ac01087f70ff21c9c38f856f15694b1608c92c386ca492c42652c187ae4afe08c8457257b21444a888c8a577056c82c52b9880a0602429c38504f60474440893f10a54a5e0108019252d2cfe5bc8b9509262cfa95bc78506b94ad604c809502f923164628456a53b026404b8ea11d8e066c75a529188821fec1778372a5131304943c12901152f760d78372978308f433a4ac5821a0dca55ac26506e52aa682c815b1e892a8e5318f4702a23d52531c155029a) (ReplayFast.packedGroup 6 0xffc1c589bd8f020d6a40ec7db0602073c43f85e3103a26e604c80952571207696e8855104225541c4881d142a270240ec5e315451f6e43f81cf03460c0442a882112aa213441288f707121f6c3c681f50e961d7c3b3881d15920ffc986481d8aee4b745bc8a01159a17fc2b047db96ea253c96e876715c9073e0d1887f0602073c0e8881d10060e0c5ec8a5f135a26e45ba858b0aee2d645c6807301ee1f6c08e49b9870607443b289b903a2025c04a807100e62d640f981ff01b215fc51589f1060e0ce45bc842125822a3a40ec87f039e07440d18301166a262451c8389103a2c544de807326b22c4442681f30afe20945048b1916f223dc2ff9238937b1d941c489b9823e253e42a882112aa1e3240ecb290712162c2bb8b11163201cc07b811d109a2154412882111ee25543c6874b0ec6158c59084931649073e0d1887f039e0c023edc84d10aa209441088f712aa1e343a587630ac62ef424986911799073e0e78099012a05f44a7827d812a02640be8803154627c20e7c099012e18a42f481c7039e200c4d687db1455073e04c8097038e27244c489b91411068e43f8301039e1e840d1827d0c5e18a42f4934924ea288440e89c9131226e60e98994903b26843edc1d7132909f6180887f039e068c04c809504fa17e4316860b0c221f6c40e8a39137a06044dc49bd880a26e655189b4903b0c0443f81cf034609f431686110bf2182c3ed881d013202540be894f95462722464c1d3260520763d089b916f2253c40e877f25c21f6450083bb080a100c46449b9813202544dc8181154625ca4dcc3bb07fe100c4c1897fa5f225f24a7c097012a008400c80f5103a162c04580d691932a8c97c89b8903b1e8421b87f70e1a4d1c1c388c9080a0ffc9a0881d0ece2a8c3968af513c123263d08099012a06043ec875f0f1a252c41288f71546274491c89d4903b025404c817d07fe27123edc097012a008400c8383144226845c0929901ea075c08e80d7109a022c412858b11ee48e45b4427d8f4249d43fc87f50836110c220870d1442294c4d080f50712026413e877d0fb21f5437e83430fb62ac4126830d24de43a40cd91968fb70eec54c8a6d266a4be44e4840b158109f65588bb1049a1d8c99f41a38f4200ac00c81a303a218bc31692750ff21fd420d843d08861104386871f267a1f6c99b827d0f021df44fa8a09140a280450c8243077a4bec11189f9210a103437b89bc8fb725e44c4897f1322267c1c3824d061a1d943c6894b129e209440e891d1192487422b899b07761bcc3ee427d8c5e1c340e8838901ea4cdc3be827d1462293c52582510c66046478a867c84fb00ac3c080190efa090c13e87db03fe26f604a840f12470ce4168427d8efa1e043af8099012a1bdc3e78a7f03064ca44de41a38f42026401080192692248c0d1875f0ec61d943b3827d0fb21f543798b21149628644cd8b6315aa075c2c5840b07e6022c5a189dd15f601cc09a8ecc84fb4d243d080990c5217a42f187f9162a264450789d1087a075c9818af08347248c9a487a10132068c31485e90ff21fd421e844104fa27f44c4897712fe26144b9830d026a07543a090da93fb28dc50489fd13620c340ec874120e128de4ca81d703a627224dec387137a093499f49958132025c7ed907b1157066c82c427d813225e451c8a3713ea26d40eb93028347248c9a487a104fa106c2208aad0fea17e4305899512f228e451889f507122de40eb930110c222ac0d1836505c644a24cac7a104fa2ab43fa860b0882106c4919349070e1e344a5882511562a544bb897f132a093407f8364952b1e843fa860b26922de454a4aad8fe618c254ac3870882106c9a48097012a1e344a58955104a2084455885506ca093454c89fd03ae2ab213ec92326921e849a387f70ff21c3438f87270bf2182c13e838916f22a5404b8095147228dc51889f5149e10740eb825106ca22ac412884d155b4a1408e4923a6921e8404b8095086e49d499c93470fee17e4314860b0e1a1c7c13e838916f2248c5568a371462293c212825106ca22bc40e888f05d20c1c06d4aada4ea182c99c8437268e17e43fb871f04fa2de41c4870d152b2bd45568a9515fd2bd6127878d1296209445588f7123a0d9433e874f0ac22bd42138a12952b0934212933e943b258c4a549238ebe1d8c3b387d90faa0ffc3798ad484fb25e44bb897f130a26541c3824d084a03fc1b288ab11662094410894b11fe1e343a58560839f21fc180827d086e4d3c9a3862f0c524d2493a87fb0eb61e543868bd526721c7c0e78761124625e44bb897f133e26141c3824d084a1e344a58825115624741b2868101e203fc24885751329248e54a89f513fa28745028923049a10944128b0b123a03c45bc8681092215d254ac0f5179228dc54a842b16152f2607a8389084e2c2c5188a4f04a24cfa585c389124620944558365049e0934556492387124b9a0e7ca5b1352073c9ad8b0b144e2f241c3842706ca22ac4588825103e252c491932c97ab21fc1808b0317aa294c1c38097012a268451080f5084e4d4406d824d066a0d9454188ad079a206c45c83a6a533025c04a928580e2035a13ec30104fa214e5ea8805165109f643f8301012e0254942935304fa296c4d481cf16620e1c187935d10a601c494c832d01ae2ae40ff841f2582))) (q (ReplayFast.packedGroup 6 0x169c39d85330e8a1f4c2ac4a0f940200b4273802b03021a9c34d863b01aa139426a87a113f21cf450287d5080a17bc504c54b0eb927e63d089f90eb9281604b81810f4200b4273802b0d4e1a6c31d86b30d62035404a87410e7a1f5450285eb0a9649ec20782d1052a0362502d2930b51280601684e700560604353869b0c761ac406a84e509aa0ffc20588230f421d744fc873d0faa27f62a585ee93f31e8427284dd13e24b443fb49a988821c9c12a830481ab060406a838d137922063ad87d881ab060444080d490ff1fe44f8881f88821cd206acb9b013234f40c0802b0032207c3d0898301aa0ccc0bd824513522bdc5688b9110fe29ea4d4c019005609145748ac116424a9c536487f877a2f720bdc77d261d03560c0887f02f600ac00c80d506da26a41b3829f0d4e09120bdc9b502f6248a4d4c0952615248e27284d50bde26a206ac81f0f4221fc27284d50fee03542f7932a81ab060443f817b01aa07dc49140d5812e025406a417b813202540bd89b5825202242d44983872610dc19e8464903f21fc0c08823067a11a440f81f912471acc2d4481f89ca13542f7881e9047208c5d0487f8132025443f85eb030521fe43f8181174222063588b9a903f207c3ee487f83021dfc43f8393013234f44ec8ad115ee0f1c5cd833d21d5207e4ec8ad1013234f4015801915ee0f1c40f487f95a2208c3d087d7013234f4015801915ee2c741de881f97361bcc37b824517222f7453d4301871e0d6a0e5c7652472068e3c68a1d11ed06060c081cb0602068c5cd881f030227040d1481f948e2b4440f92e3132e2bdc5338a7a903f0eec201887e83470c040e58a47070e06040d1809510462c743d08b9b130626d44fc878d12a6207c4408275042e27f456892fb14f61bdc49149fd842e0e3c4ca49f9870e1d243af87630eca1d9c5c88b5f15a21bcc2be8593071e26543ea82170a9609d43ae887b0c6e20945ca8b3f123a19fa4eec27506ca492c43d49b5861a0c3c552935514f526563c0835c9307025c124824f049a2e5498e8aa490a706841b2926d10c9208e9928ba88303072c0d1830125e64cec1ca8437104606044ec898306e6072c1808b9b2676068c9798395086e26d40f688532672291c1c384e509ba00ac010824904ca4ccc3fd861f0afa2654348878d129a254c40d881f114222044e88ad113aa11944cb830714fe09d24eac3bb069927460158019261a0d741fd8240936b208c0e5818113532a8c4ec498382462a8a0c0c8230602072c97981a3148e026404a81f903020eec1fe840115a221fe97c8a7a90a7139426e87530ff22ad430f48238602072c979933b086e068c1ca84e509aa17cc0fc92fd08cd072e0d18301013202542c781cb03f605f42f488231306214c43f92e500e24a4c1968307132a4c5c1268a99100a2ae24cac7610eca2dc2411c099012a05ec04b882301ad21fe52d88051471208e0389293060e208c3b3887f14a6214c1949317049a2ac243fc82307760d0419c9353082221fc401880517ca22a621e934690ff4be451c482395c22b6c40283411581157e41188a88397068c2c1858f060226a44da89d113aa0e1c3b2878d1296209447b81cb0bf218b491c887f01fe26c20e5c1cb0346163c4d489d10b06275429483010eca26d41c3878d129a206c47685491296209447b89fd0b0627542c789d1132a27e20e5c301135226d41c381a30b1e27443b28599139a1e344a5882511ee160c4ea812b072a157c0e5499581e2048c0809239136227744ca49f98b32273425689f893fb0c040d1858f135227443b2858313aa14a44da83870f1a253440d88ed0a8e173c094863093f304bc94e81ef136126a60d18205135127d624985629353068c2c1858f13520c024f8c7a10fe927b65ba8803162926a604c80971546173c31481c713c227d45078a13070e1d944d449e1813202544ca89dd1eae053483449dd8132025c4dcc19303163f624d4c5290f1a151c4a6897f92ba23b22afc5290abe124c4f0887f136203fc91c85f90bfe27c43d087f50e3e279243fc099012e071c0808611038a27c421a88031391157e04c80970ac6157c07f85f9038e26c20e7cf7b094e3de20e5c9ed100a27220d1c3010042006443f81a30396073c4bf88030ffe2cc452d89a913da26e42c5808b16aa01cc4e2c099012a28f475a8e8f0c5e055476249b9935227b427284d50bea2e924d4ca5b0132025c04a802b003208040be817b130618a42008ae1038e2a2c11e8a27043e265482d81891fb925fe0e78a5f17ca20143b08b3512fe297c04c8097012a00ac00c89a9040205f40bd89830c52100457281c7047a2a3c515821f132a3f740c9908c93532dd45f284e509aa026404b85f513e2175455190671fd218b40fa90cd033628aa4c1c099012a08041fe817a92ff0e242c5857716b22e3403980f70f1a25e698c811a839f26a43ff89ac839721fc18081cf03962704104898312f226e41dd840312fd26e6971846925564c420e5c87f039e08240e5494f929e04620e5d29903951f6e2f482011371072e43f81cf06020e243ed92ad13ba026404b811b01e203d44e281cb1361271604c8097004200645518a3d0c52022c0e3857f16f11f6e180838910aa20844aa87db103b1d943c647db839e1f6c40e89c516d127762f489b8938b025c04a92ea9383) (q (ReplayFast.packedGroup 6 0x1c7427449c5887a4b2a4d8c7a70fad26b61f7835a9353012425e848c907720ec4ac8826934b3dd40aa912e934318ac2f9499f8d1209924cdc65311c12646020898d8142262628f897d9072230c47449778c5e17ca4b9c397086e1192415c949105525c64ad892a92c31ac42d3491d8b06189a47bc21f2295233e21b839708d522de0ad90fa915304d41d448a38132025c450c36b06ce071243fc96312c121560e8879e904b16e40cd813890430dbc235481b840211a23edc1fd08d119ee2a480a0800b027c00281388ca7256c467464d8aa212222a4c839118623521d2c90b12b2237a081c951114503564b188b6811b060404b809501aa0234358810310fe07443168209067e081406c807101122d441d28b11131a1a9c401838301ea2d0c5ac811d135227c438f884d153a1c345a3882504a2247490e4527887e0bea26ec0ff03950e965888b51141a200c9228b588207023406a8181012e0254081862f06670cfc06d4103874a060404686b101aa1a9c0818b6d176a11f419992b5154627a2199c01909aa00b4252848903fe27a404c809504fb42f47a8815520c5040e0c0808d01aa040c1c4838306fa09f419987db067a11a41ff934084fb09f4199c8f7131109f610389728207023406a818102061f6c1c9833d0412026404b846b154610d44d8906f20ba06247ef410381aa25c404c809502062a8c0be89c904fa1e8430587f9155a27c2081c8a912e20e94252808d01aa060426e802103a218b40818b1512fa1d943538b2108fa1e344a689551036208447688550232152407885270ae9040e06a862d12e20e9400c84d5005a1294244808d0302200c4bb89ed0cf6253440d88a1122e194c4c881030d4e2ef2081c765094a1ac427384dd012e11f434d8bcd0c66193436d83330e8a040c39d4991894a1374010897c8ca7200c25284dd0042194c4bec69b093d194e1b783670eca15d43ab875b0faa1a9c36d86f7177a2a3c23e92230ca64b7c57249778c5a129426e80210f421fe44f8836f0e3e127c2ba8757266d22a606a89710b060e942528181011a137401089910eca25cc4c48803135a1e8430587f913e20dbc38f849f133e15d44548757129a1f54353881b0db6266c48b847d0c6619324b9c7db268525c625283a50302023435885a511ef0cfc94948a98cf61e843c6875f0ec61d943ea86f316c519ee40e8b74874b060404686b101aa1dfc2c785e310fe1a9c10481f303fe19ec4c48977133626944b98803070610843b189ad0f1a1e84454894b0faa261441286f7026a22dc1d2897c8cf725c406a887f012e02540c0808d0d621dfc2f1858b0aee074406c807103fe07cc1048b790cf62c445a88a0d139a200c1c1842116b204743d088a9109a1f5457688250dee04d445b83a514e519ee43f80d503020234358857703a21a9c4b881f316f2025c04a80d900e2082431689a1170a2cb45da8381023a213441288f7123a1a6c5e284930c6619ec2b2870d0fca27c45f049a183a20e2408e884d10aa209441088f712aa1a6c3c6874b0ec62eb44fa8b7c92e3060419f808c90ff0604046833f0f3f025c04a80da86670cf4199828f05361e7c43f8a051622200c5a8487f94da200c543479f94562d62046c0d50302139c26a8099012a28c4594879f0b1a1dfc2f18bd110062f643d087d90faa0234206870510fe18b40be487f8d2a21fa046c58f134228c45949245144222a4581841d0efe178c3d087d9077616345e8838913ca04d4551862d01191e7e06a879f0c5e18a42f489e50132025c4f0479f96d203545188b29013202543cf817d030607440f481fb0776102c51089a115b60e0407a8773141d1e7e4f28aa313ca2da406a8a31165202640e8879f160634f41fb87a707e60eec54183b915b6106c21c83770ee60d3455888a10616206c409c8c708ad1e7e06a862d14622ca420e83c1138a26841c0808d026a07cc510408d83a225c404c8097011a41a47ec906709fa16b429188df03e6204c51088db033a132c08c879f10aa0ea441088be938b135404c802d003216640f7812909122d3451089c5026a12b48314a318fb6279404c809704122a8c31489e1838e27845104a2b940a2a3a513c36f025d287632a875c943303fc294856294274bd41a6487f8f42139c26e887e941f4b5c1a64a05967649fa06ac0d51735214e213813510a527f63b389fc90a70e2407a8852940315b430f49f98252082a4dac77d0de61f52411c43508d5040e12a82fa81ab060435880d509ba008434d86b3093e27e43ab877f0fa216a42cf8103104610144da84e509ba188c4ec81ed154526d619e8399086e248e101846a904727e43bf81810d621acc2d488230e824a4a411c1810d6227e43bf88230f0203543e8875f0ea6026404a87f7136a05f449149b58d6616a41dd833f136a0db41cc829f042e2e8456889fd86fa4bda4fcc02d09ce00ac0c086a70d3618ec35889fd07260e344118a0513f127f601084dd03021acc34d849f0d4e1ac406a84e5005600645008a0f10460cf42018405048a27644fe829f06da0dc4235820303e216a42d386230a6615d24fec405067a13543538019005a1acc245802109ba1a6c24f84e7005618ec35884e50512284c235836f086a188c50c8aa309ca13544fe4a198eba15d43e585590b3d284e27384dd012e116c09482fb0b52) (ReplayFast.packedGroup 6 0x12424549a988e626a24f2c09513c91896239862496eb026493b446d870e11b20a2c0990289050604c8140828f02640a3414981320522251c4750945126e23a849a96e3025c91740bf812e02fa5b6c3831825050e04c81428a7b11dc29e40ad812a02b2244c47309112da63b89222894311d4250449d88ea127231dc4790c75121e2398486891f11cc247448d88e61232245c47309152d8e288924896a311cc5a84b5f88e648b2486c93912192d66329882896ab17045a64b51809e13ac2ab8673091d2d3631780e2968f14442744a378b7e28da071c4eb01c528062878a009687133426c85ee9277243c49d4b3f8cae199c3ae4b3b88e615442474b358fca1c62502c5170b7618ac5024b2d85b21c5a40cc0410566192440c406180c22cb2598c6770d752c460478b10965b018c1b94b258d8a1c6258eca4f00ee0e144ee4b198a2a16ec315861e962b4a2c13a492d925a1b92581c4a700822c0c2904b1180722c42416c8c310592c465818afe9617156c08785a096072384418809e95ff12ac2904afb8566453257bc47309d61544027848895eb1f0c2ed4af180ae293a576c3650ea2493c456424785260dca11fc247003a08fa574c1b706e528de2de875c8dd328dc374429d853a0dca45ac365119622d242dc95b10b52b9636086bf0c6e1a3a570c7750fad2b6e0238295048d193623984eb097e01243264ad595aa3ddc7b281511f6d2b5656a814d02b6440256ad13902aa4372568c2ad1f312b36414883192b620c2564c47709d12b0615691a4957311cc027848a956b2ad47e781571ed92ad60a9815f221d2ac63d587f8955b0b4c6d74aa5954a05640a7815d1ed52a96552815f02ae3d72552cf7d02a6437a54eca2f14de0c345324a7b898a130c3e18a7a9533112c18a400589f6001254ac6a5048524864a88920913b230c44e4a8f8a661d7253dca7b0dcd25064a08750950f009412048679226219a437c2d9030e21ba52dcd85015232aa002c005233d28e601384e89343240c470492b9256256c470496788861fe247dc95111f5241612a82fc91db16ec4d048c191d221c64618870913713a444cc6d70daa1d72002c0050f7e46da437c09714b521b622581de90b3005c01282d3048121462398049097a122a41cc4ff09fa4842407d2d511d9131e01884e887cb1fcc31143a38f4e0eca1d0c4790eb9076e1c984648277230c41c4005800a140480f40e38aa217ba002c80f09fa00140d991b4800b203c0c3890509fa131407191f123e644dc0de86e721fe04ec785800501823ed2002c4c709860534002413b898a1b9c495895b11c2226443584550275038e07184fd218d038e4078187120a13140de81db2242112c071814f221a1b9c495895b10d62264470813b83c20c64039852481c7112c26280e302764432176c93910d904ee373892b12b621ac0ef40e3889613f427f84c70986077c435886f12b6243c42d889b12de04ec09c83150632202c1d083a301c6093413987ed12ce22ba0edc905101e061c0de912114720bb40a781da85db030476a41db898a2a1c22584ff0a02131c2618929125624bc4ac895b127221644358899118204ec09c81db062a0c641f283a101c609341bc82ed023621444474a39901e061c4828a3902b2053c7b44a39898e13145478f6914724432547c4c5150e131c26180051f39240e4ad8902950f1b9c8db48af915e0d924b3c95112cd29ee49792630bb5203e482880e94e716ec3114a5b817e25ae02f80de920b467c15591b6901f131486486e70a020c1c53d8a73206e11344078ead120a033480149058a0213f4824892f12722414495895b12d613e4261880b0fbe296c545904694b716ec52d480f8a0213f482484ff209a24bc49c89051256256c4b588e109f2130c03880dd0c5a2a1c82387dd0bae14944078e370a7e12943c582030b512a1e27981750b76188c2f785f30fde1dfc3eb4a7394f6131486486e7125e24e4482892b12b60c1c54380c11e16030c234809511320c1c27c84c3089a0c5416c80bf0182008c0138edb14e63c6c545c15d0bb529ce27e8f1d09f218a45394a8794f6030c53d84c521921b9c495895b11c22264543913708aa149418c84a5095a09bc8f4916b14ff11cc277804d14fd2a1e1838469098a4324373892b12b6238453d809512d6226427e84f9089a0c6418a827305b202fc0118017004e2a1c3ee8d0f0a4a203c71b80731842163c2c18e2f09ba38c2543c8e109fa13e42798525094a12b453986290c9a47e2539c4f3012a360c0548ca924ee29cc8a0814f221529fe335848a94f714047f384c521921b9c495895b113213e45438a7b018e3b0a53dc09714fe017c53d80be950f43247a98a838072294a53fc30701bd29ee16c8315089a115489b4a738b76188c71989c90e8929b601c80a094cf149418c8a5f941a239a52dc6290c45294e2628a308f231e443ae4a4f807201e2525c0490115291e03284b3093d24c617d873a800b24a44988959121e216441b8004946328c40504a3d8f860ad40af8a398dce48f40514a3793d2241a518d23d0dcd28ae34384b1093d28863da86e6941b243c44d4a058366187a014c029003613d405649f5835a06c41b949ed849e48724f4c90f1261279627780ac8c4b013c24646218c4a136431049e189b6138c30f49cd8f5618243fa49c98e4a)))) (q (q (ReplayFast.packedGroup 6 0x51a091c12b02460dca5eccbd9104d08361068014a50b1c2c38287a325094ee63318f64a76f152c94553b58da61b442ab854f0eb94ece5ec88dea76306249d5c5012756147a9d7c84511d14eb643988dea757237c9208ad0a75320b447453a7802a4e9640a8846a7470e8c0a453a191b2238a9cfc97d013d4e764738520a73700e4372923d01414e662d984ca9ebb06cc7ae5397a5fa158244bd241112d226e23a889aa72b008c04553938b8e07329c8c6cf0e6d08e63c2823890f3120446988d510f220b4114800f00f14e3e3d383b4a71b1094937538b8c6e1d729c4c5c50b864dba9c3c5c509d14e16021864909054e0e02e850701654e062b8849ca6ff16c42d7803d0952125403b80f708fe120424a84970a8618cc928423984720d62875c4bf21d5226e288889aa6fb0b8405b52d5828e4b540a1537b80ca11d425b88eea6bb01949ae525b8a1a496a9bcc37105f94dde25a89428e5316ec2b6862909461ca430e537580d6400e23a9002a6e71eb421e87f6a6e3172c2e4936f8cb619b43ae536d824e4bd49b5c84512114da649d8842a6cf062456853658aa212bc2445363809a13bc2a884bb09114d8612e863904294d7e3248a40a6bb12e44a1535b8c5217b2520c6c50dc90a76087808a85130a2414e412d825a29029acc50910e54d5629e875ca6a711f4591535185ee0be41b9534f8b7618a42f741c38382070c1b94d2b861a34aa9a4c51709d14d1e27481470f5e0eca9a1c13b01414d06244848b0cae38c299ec23100694cee3358624a66f111c1a1533580ce01a41b94ae983762ba2458c8f3116123c629486330a8e193c48c88f0a667093c58a89eca65714a42b0854712fe23e2994c77b0f260d6298ed31d01154c9645a89010ac248e42d785d8a63b0a6c06d5311804a090a987d2c910f609ea985c89917994c0e39b86910e754c0608992fd916a240295ac47525694bee1768840a5ef01bc1b952f58a16064c05952f38ace14f2972c78f0d794b8e02e850703120534970c0b32486027a96fc55109114b763678bcd81322f3296ac43b07454b460298076928714444a152cb8cc62d7a960c6870d754ae627a82c9009602b295ac6cf168d4ab634584a0a5570a9405052a78ab614fc2d250eb89da43aa94ec50b033602da94cc22f00694a4e33b84a28a9302842a48480a5171b4c942c6d10eb949fe24b82d90cee1cd293bc7b50bad49ce51b875d0da613a2917c0970a321cf43678665245d49b623984ed09d149661108078a49f099c03c524789da491a925c2d915ff1b3c288873d15fd43ee28590faa49300bc12052478ce22ae2887c2a504de443c578522f93a24502916c2a504de2b365368acd149d488e15080a0a26f13c4337865d226d47ce2e4875ca3e318cc127867d0ede247c487864ea28313c43808ac98f9a1f1c51b8ac90eb944e627886610caa44de51b85f30bde1f1c504512188720e8a7b6c6cf057a3db2887cacd14d94436329882b1a1f343c53650fb833602ca875c66316f1437e33190dd89762d7a86dc017091541a6258848aa0b3013c338848e8ffb10f43d687fc943b198450e5003896a23ba456c64f123222b27edc4cd09b61c127bdd2d910953dd63678f6d8e7e1c125d2c50d17493d96367873d0e093d7628b86229e2b2f84766c6d30da238c62a685550eb9049e2d685d88243049c0904e2f8276027a687c04109522bc4654c22109013086332824098271d0c332870497cb1dfc3ec4be189da1d0c331870497bb013427784b10cd6122a5ecd24101652cee02684f316752f563de86ea97a31a1c24d4bcd8a2a49625e4c63d0a7e123a5e2c7bd0dcd2eb62be849c975315b424d4b5996b212025d2c05324b5274610989d09743245c48f4b958c5a187a339c6e70992176a32fc65f0ce61d725c6c19d1169004e91f85b3002604e25c2c53f0bb1004e0098872963b00e404f4b118a222bfe343873495a3014c0594a2b855a29b24e8c65912df1a0c31d496d80a602d24b1c51300d602fa4aec0a1000202d24adc295011525663d6843d076525461708b7c904b066c4128949801a02ca4a3c6c505c21c624a2c4b5093d250e343849e852f01ac4654285850a0a5c1b9494180722c7249fc4fb162124e627d8afe926b0aac568485383a6214a489c38b13a12066237881887cb14541f2482581262092477c50f24e511fe237847e890711bc241448188de120224bc471092d04e60498138816f024405b40b1812202c2059c091016512562388494813f023c04f40a3811e028a052c08f014920e627d88389197144451548499196212244ac8cb11292216465888490af232c42b48af92a222ba461c95111dd211646188448997256c265401592b6005243ac95b10e923fe48988fe91e7244c479485f9226217a48cc93f1231245e4ae8940902b257440a490f92ba245a45cc95d117122264ae888890bb257442e420f92c6083a073c96301cd21864b188609217243c4b748dd927225b240bc949102d23664a488d890e72564439481192b2204246dc959126922ce4ac890a8ea3251c3a848b1928a1d42456c9430ea1132e46e84ca90e7236c265436591660d92425c8b106c9211e4568364841f21cc10740e7908e039a424c84b01cd205642480e6802b205400a4817902e0052408c81100292e06268814296fb141c048924696f3) (q (ReplayFast.packedGroup 6 0x10042345515816e225c18a5513889a1f04405551182b6028aa87c31306fe0c528f5d1eb05523f0aa86c2a31531542e0bc94faaa1305bc05652ab807e4aaaa83c7d10eb9541613782a50631540e25294e8a98b0a8ca625501974a0b84a7f523fa48248faa35c50b28d553fe44b8312a9f7012ca7d54fd89c21ceaa7dc2c5015904e602b84ab027224e2a73c06b11ce539c49d84c90e292ea62878ba8a9f315b4a4c54f79342176aa7ac4e100694eb69d6851ca9e701640c680b2a9e3014c01c852111c2237c4718831248220ac58e80b300ee052c0c3810f041553be21b85170ff553b622381de950f005c543486b80ca127a434c50100a6148409cd3a900f102c6255893927522bc2006c18903be21ac434885b248202dc05884c3001a04e2a75c0e9034a050aa74c06b128519be140821104791976337865d0eb9539e28988e711be24ec45986050c02061c2ad80bf09460b6433b871aa9cb07cc05f54e3836615b405f84a30c420b6433b87df0e35538627e8522a9bf13fc27e9204a79f13ec9e753cd89a24f32a6ec0490919536e1be834ea9b3109c45a54d7849e5356319867ea9a7100c3ee54d183222b42a67c4ff0a4553360ff92b8898f02642e583af098d509e2839426915b1b1436688aca9971b3c27893ed156213a2a64c66509ea0b247b2527f80ba490446b927f0169531e120823f04260d543ae54c588960c62a61c5b302a204e257ac15d0b5a2bd2a60c92b0dc952fe01e84ad08fd52f6020847ea86f12ec2a89468974318cc3648ba12439509e46b924100ba509c059855b286d52ee02989410442293a376c4f109c61bb42fa54b980ae125aa5bc7b50dc552d615680a0a9670ab452954b18cca1c0a717c5db1c5e2422a57c019091123be23a84af11dd52b603594ab88ea23baa54c45f068550d6a1a80a2957312c455c54a78962491aa52c37b0231047e07f9238822f047c1b08116a55b01bc95652f780da4bdaa51c4ef091152862218148a79705bc9e54399810a0e64097549f904a20baa4ec7e50e29262627d8988a937255c3c654998b76143c30e41db8676076aa4bc4ad00a614044178833248220ac05a80b300f2518c07a842b049a0e149625495809a123aa49c0530a0252469dd8076a91f4ebc291548d8a0a1252a45d31504e9522605482d2a90f14a42a35485a7a20d3aa41c8e50a3d488e4189222968f11d45a3548190622384292547f80a61404568883b28c52bb63198aeca8fb01ac289849c97a314445e8547b9056238c29244c7898e051aa3cc4af090d51de256851ea8eb005c988547389fe1482513c395144e119aa38c33508d151be0178242a8db141ca13546b83362b42a34c4eb090d519e30892b29b0f13cc0bc80ac98c70e2407a88ae98c30f5c1ee83cb1bb9317e6308d6f18be0ef46314d6f98c20f041e38d6e9aeb0ad46c34bd980a62f6403c4d6d80d62512630cc611ada0f4c6ba545d85524a8c8cc4f93a8ba3e4a6c3c2af22ad35cea338d871ae60ef46be5467a8ce35d41e48d6ea8cf0f0c1ea8d6ca8cb0f1c4fe4895912a249aa31c4ad007a01daa30c0410141517e28080b4a8bb0ab47dc523f91be1482412d23f2482142c41251c9820e00d28b6c78706b9456e15a82b322b53ee67dc91c9055e45927dcc2a9054a45b27c9d4531f720a8c7c9545b814e0b5c02380d8a8b3140405b54578a021482a2ac99b0a41514e15682a705563e22a28c0410cf611faa27c4fb0a41513602e80531e01512e01d944980a601e2a23c06d093d511602b93f2a73b0c540028a0d2739510e9208b7ca883018404544998aea12642d4543f8d8a13fc439543d8a4a1b94252863d091950ee0c3855b0c0d50e615686e6a86f061c30f5435a4ca1762a19c5ad09fa132aa18c57b093950be2808ad08bef017424b45f18be213442fb542390624904a11809ea85b01049de542b8fca1812a14c16b16e9509e02e8494a84b25f429149418072014c4b680b3149e01dc21580f5061209344a05423800202ca363c0570929066601e846f0b66024c47088df11c6194c2659241105611fc36386c9016601dc03c85430a82245c0cb8199070a09344235421933611faa0fc041013d507600b80230b8205bc0a38b75015a17cc21d83f70745506e25b808b0b121272a0cc34f259e046aa0bc24f04f11c2e35182408e071c0c269870aa82b01cc98b474b81ee0dec08c884d109e4a0c96685610e960d32a09c5c70289096e01a825b06e550463d187a509d1503e00b802504895036253851ea81711cc27584e8a81313cc0ba85eea80f1e843ea540588620ed2a01c20107fa119a940c4410e4e4a02a00c71f0ff54ffe4e487f6a7fb102c18053fb81ea0462430c86110994fe628e83a50c014fde26293f591c614829f9c5010a424ebc05a53f18d9e1c1a9f7c5ad0bb54fb62dd851509d14fae51b87c70bd94fa601f82b301414f9e39f85190e694f962d68600a7c74e8449c53e1857602b29efc53d25094f763da85eca7b71b0c3da8706a7b3248447d867d0e9e15829ebc9e10c3a110c3fb53d582224caa106c20d04814f4e5d089eca6ff015c2d6937ea7a34d5c45253c784ea4f1c32753cf91c2147a9e6c4e30e094f2e2e085eea79309d491393c7921e21f29e2c4e30bdd4f0e2a5855325154f064c493bf80724ef60ad809ea7774ea428f412b8b82) (ReplayFast.packedGroup 6 0x4174574841b158959a6b2491b28e5311d439456678e1a173cb249665aade4262b24c4fb2c91594602b9650acc719dc24f563f812658fab30c4552cbf1f94405565d8d0e128a458c5291162521ab2dc06b09fe13f48018f28acb31f0cb2bc6c50dcd5956ab78ef48ce70aac3e1815d0ce51ca639493ecaca72464327565189f600f447088df11c6194c46b882b297e1204a5c86c700f21dbc12785291741593e4968f849adb144c6b655d38126574ab26c5fb0995592e96392e6ac9300f449c813911c2237c135865311ae11fc24094b90d8e1dbc90e94872c8f23cc49256458ede489e913921d258e2452b21c7df0e755906203824292b7011c260895aac7f16cca1f537986de4de2b1ec8d32c7727a4375563981d200d2b1bc45503c158d627d84fd23ad58ce362919a86af08cc1c6840706ad484e27f84fb242558c622a8e26ac5f1304360429185220a041b9562d8eda5062b15c30f061634dab14c2ab2c4f1efc37356258e8a1b0254cc2ab153155fe260957e9eff06f47bf53f78316588214ec267053924b693080430c920a9c46893f712592cb65968962ac473e847d28f610b7250fab10c14f10d9587e2d981510bb154262799508ac3b2ba405d9278ac37024c2d985232c3350fc46f56178c5213cc2dd81790bdd091e1418246ac2b129cb09c4ad1de9583e0748148abff129c25695ff2c1e3bd2b08c16f0b8217d2b07c0c1094e57fc7ce560d8d1249e2b05c18b0b72180ab04c8b9108d581e0b796058b820512b01c5770be9574604995d0abff57ecaff56018c920a9c37255ff895a129403594e92006144c035849f0cee3bf477c84ff2bfb53843f294e6abf703047a555f984ce115418c54c1a9825382afbc04705a1236e46d8928abeb57cc2f787d1146d57ce2f985f10aa628da9f3c6cf27cd4aee22781de94c7298c95d9066a67b08ec99e524980364922af8c051249e2a1a052d265014957be2d981550bb557b60de8b7100460522af5c4d109c61c1aaf4c1a702891bb627887030dda1c22af3c159216941e683c815f20e5579689d815f2289577eaef9158abc713fc27e9216abc313fc27d8f20abbf0abc8d355dd8582576e3e98702abb30b04a8c527389e249ca093c15b024d575e278870109c617b2ad2c4cd2b49575628286c6aba713f4ae8c5b910e5573e3a194b0ab9b0a2cadd55cb89fe42828f9c5cb23e5572623f899b93361492ae3c4d109c61c22ae2c8e129c1570ea12809eab8315a43ae55bf803e00cc11e55bd8a2e02faaddc351047d56e626684db0e110d663c28358ab6f152c2fa55b582120dcaad9c38b2a454f9e34393e6ab6312b4ad155af89e21f4c0bb88ec966b142459a55ad8082129cacf944eab5712044cd956ca83b5094a164711898a1c42a0cc37b28314d0625d93408027024c009472f93e21cba4aec50112b935be279941c98c331846b755a989f65032a0dc06528354fee1bd93fa8e53143c3944a3d811e28f27b6c2bd1ed92ed63b48bb4ab4f1d8c3c6545d877651728adc2ad22b54a8e15692a295f70ad457d54038716500a9f3c2f527cd304e15e8c128cdf011c33745f78a0e17daa6dc76729b528561be8a14a5e7170c979492d925a1202a85c4f32a1554761fe951caa730ffca9c54a3809a528aa4ac4ef292945b61c7916ca7fb1e049fe49d18daa2742ad2c4db0e0d568eacf8520aa3313c4a8c55a186b608faacfc99b09013db6278829b0e86011c60986651eda0904108821309b61304012959d8d761b04a0d868eab230b04ac8559b8b8205ac2f9559988aa0c52acbc7d32b0d56562d68602ab271b1438b47118b5a1c44a7083a50c09207e40f8730aa6b011ca9a559185360d0aac7c7b50dd5279602689e4ab1b12cc5bc558b80ae518aac4c4fb095652e29afc2a726bd4d6e2dd935aab0f17040b885f4ab0b05a41d581a90281560e0d585c702d2050aac0c68f0d7555fe096808aaafb148c4be9510aaf70b347b25579a65e22eaabbc50f09d155d625392608bc3178427455738ada2812ab8c56d096a2f42ab7c06b26ed55b627e851eaad7014c97a43a188ee0e82ab4c2c90e11559e25d8a7eaacb530449c5563807609bc09c556180d623baaafc5770935557623885ad0a0621caaadc7350e66110c36b9236aab317040b58b4caaaf198ca1b54838bb213f49319482aaab13b425795538cc6121a82cc4ed20b1554602484b309114d962759364a79713cc9e5554f809a1544a51554d830a0512aa5c56d0b41552628580b2a6b305bc0148b74a24316b49ac473987ee4482399c73909b61ccaaa3c4f5015955162b7861e8e5f1fec4e2843708291cae395872f09d12ef63b8834c95ab2a9456a4bb98f0e0c02489c78712252ed61ef822506952ec63ce83a697230fb469e4b21830202345dc8b21176a2ef2590c18116420e4c21b8bb108d608245c84bb183020cec590c08d17720604590880517612ed63ff8bb197621ac45da554381aa4a7aaa0c0d5113d54fe039827aaa7b093413a553b8eda0d32a9cc38b2a6f1e041ac5535851a0902a99c0951d2554c63cd83a8aa5f11043fd552d88721cdaa95c8e70a4554a62fa95278c7a14fc2415525871a1e1411b835caa4710d42335521a5860472a8fc39106b549fe283927e911f22bc44782e8aa3b1e1c986551b92561b9aa8cc7d30e0d24464228910aa2f))) (q (ReplayFast.packedGroup 6 0xe2c1b9567d8566452ab3ad675212559ee27e921aacef0104b3956758016010484f94812969488e02095ad289e18f44709223048159ce4c480a0acdb1e4c2d3566b854a455ab27c62b0b760f92b23c517036602faae8c7930d7d538e393872d0d7112662568ec88017002c06184989ed7156c0c395948fd700f449c88e111be238c32988d7105652fc3f584809697031c75d4b2d85561f0c37544998016126425688ad818e3a4a24cc4991f2d1e461b982470f221ae224cc49900d62cb427f84fb115a3f32596c49900d63d4c005966d1f46126403580510a42238c4159463007a01e41398b2d29c659d2596cf9d0a42238432994bf11c620ac46f88d703a21b1cb2396768933126427f84fb09fa59ac456c4fb2c9d1266b36800b09323e8c237852111ce237c49d88ad2ce659d47d286c52ba22cb48908f53096a1d145a54b2d9f8e3dac4a281a70cee2cb2b3ac03d0a42238432984810c7a238c41588df11ae239c485893b03a2015c09c86c7092e562c139855d0cee59d436282670e8a2cd43f286b9061a1e2c4065675807a29c42405673915a538cb27d56f1f39538e386803d0a422384329848111c620ac46f88d703a2015c09c86c7092e562c139855d14e327b45388924915b1484473893b115a593cb358f531f42144c31694e2acd73f34b28d3751fa9593e29088e10ca652fc471882b11be235c01e81d102721b1cac5967704e6591e07b96239202281642b8118915b00f429088e10ca61204a5f88e31056237c46b870d09f222b428c81b30c5a02fcb3a8f9c89f3015c3f54499acda002c3178fa30932019c034806b09f213fc27d84fd000a3f247e68177036616ec1f283730246591a27cc0232ce601ac028892d0c5e00f429088e111be238c32988d7105652fc24080790ede09ac5028f8d1ebe1b1c04984f90a523e442dc96232cd528160288521004659cc035806900ce18bc502964f2c4659447e656238d8a588ab28c8df08de3dbcb2895d0ac9f1484471882b28c6043c4708653297e14fc46f88d70c5e14644e88f9d0d8e125c2ad86770b42168c357878f0f2628dc1b9853d2ae7226440f4a059f3a148446f88d70d8e156c5028fa08fd700f43f544998932593a27cca0526ea156c3638f8c8933126427f84fb09fa13e47ea95731f9913e627e84fb09f218bc45681b3140a16ec05f856d0ade0f9417b800502460dcc0bb964788c2082a456d56f1f911266317803d0a4223844738653127652fc240853f0c7a22b4b23849905b23e9436287170cee2514b1181a702d61704a7595e9285217c421c8739048e4922b11c46f0a42237cae8967d1ed1126645685f90a42238432994bf0a7e237c317846f2cf6588c36295d12cfa3da428984b512c6127424f81eb036206b424c567d8a42237c4708653297e14fc471882b11ae239c485893b007a04e4363958b0ab6043c2d1878b166a1f94186880cac47238432994bf0a7e59ec2fc88df08de3dbc0499622acf7069c0b58b43017d591e01e852111c2194c24094bf0ede237c46b85cf0e1a55bc7ce805702721b1c24b95fba90e591c4f648ad8a42237c46b88e7127622b4afd8fa0928b144c4a244998ad21a2c24c96798f260dcab3bc6c72b1603dc91c55fb8c5e145c0d98a050b7602fc2ad856d0c460b6436387df164a3f32456c03d0a42238432984810c7a52fc471882b11be235c38688ad2ade3f2402b87eb82721b1c24b958b01ee1faa456c5190c5e06cc50285bb017e15bc31183e505ee1cb439395fa8d971b2c45656758ada128c3968620ace7069ca14566dacda3a4ab38c92b0dd559be2198464acdb031c005537f88de235c9bf8872acd711bc46b88731742125ab34c6c50a0a21cab33c6c50a0a132ab32c8ff023d49462a1854124a157fe21b87faabf70dcc12387930d71002eafd95ff00163d2ab24d45524c1002e0059092832b13cc0b785c1015a06542fa4b1593da093c0898b14ac530b64399561d82ba32ba8f8c5670eb942de3d783b69703015c27d803d11c2237c471865311ae20aca5f8481297247c403c400b801641ba538ca450231288645a852b0ea11fae91c92db13d906561508a208017427c005892d2101002e75d909f032a1fac29288e111ce237c471890312e2194c49d882b21422e040358513216e1b1416284ff007a11bc84d9003096a427424f91210cee002c5388717061201e25c0c03d090218f446b846f170242de84a867321352e0616295f1058a13fc84c909b027252e4b0d82670cee417411f924902da0d44a7d961d17011fae0ca950b0fd651ccab68521000a01ac562d00323851fae0ca909f1d7623844b888df08de1fac03590a10d8a13fca858ac50dce1efc84a4ac5aa1613cc02582a1055602b480190b702de574483047eb91c225c43f586c52a1658a484a47eb8b9e59248dc4195a13e3aec29296670e1a238446f88e3120625c432988d7116620ac562956f007a120431f94bf0ede0014b3485410ce6467c09c86c72972562c9bf827304d64874088891f124a249c48b88ff116a15843f581950c092b1601e88e10ca6120431e88e310561c3402582c52be22b149bb9668958b00f44708653090218f4471882b2be2237c46b870d08de599427d81390d8e52e4ac5937f2ca2099c139826b0ab648740878111099608fc1209249124e024c1a88211116a) (q (ReplayFast.packedGroup 6 0x12ac4bec50513190c9619280be91d725f447580c91d6d23ae0648e8f0a0a032401f88eb2b8525f684b955712f95c2ea1280a292fb032474980c91d9200fc159897cae1318f4a1b56db89da198c3a195530a9a5b6aaa9c4ed0976554ab83c7950eb95c160648ef2ae071ef4b4f5701870e09d2b7fc7c30bbd49a60a69268adfb453c1598f9aadf729a41118a8092fb02844be94ceadf34674157914eadef3d44b7ac03f210d58de4958a40a4c358dc93056f389921812b78c4ff09fa3f52440c75711015bbe3178e7aa5df4bbc0a9815f20cd59de02088310ca6027c240847f029659da9a7c4f1269d5836b0695a8abcf056caf356ed88760ee2b2dc7d32cb5541e3e59506add741dc0a69064adc3088c4fe4d75a84a028257dcafb1ae94e4e9c981469aeb35d48d25695847e4924b4a54c38b76280213fc28b04fe0dca4a4c1891292530ab66c2af23495b1e1f58148ad33120423f96778c7a14fc376431b9fbe5b3418d906f2d32426a18dd6e106363db47ef968b2d8e59dab74d08502b241b2b63c2a12d8d5b969ae8fe6ad9b034c18d5677a12a0abc840431badca5a2cb7296e1085a5ba402080a110662344240863d0e8620c447096cd28e63fbc367967706363f9ab66c4f12d995ba602080a1106223847508fe92ada51cc7f58b8126fe3fbab73cef1055e3b7ab66cf752d995b7e1b496deadcb3f7c75d94bb8a02515c02094bb11c14dfeab88fe6970313eca3b84fb0082023c47088df11c620c4329882b1a1e2e04240847f26fe5b8e3b785410d955b86216909eadbf0d9c182431ba5820c6c58856dd8eea1f62aa5c4b52a953a1e7438142adb70b0438187cf25090296020815f014a5b663e093eeaa9718b4aa556d789c617d2b6ac4ff20ad2cc631e8b30ada710b477d5367a6ce53449d256d181ea10ac96256cf958a46e2b66d473204d5b2e3e085dea7bf4f349ef56c98c7a56aab63c0412bb618f4ae6499b93361202b62d6bf0a7e5722b61c7d309e21c22b60c7431fb550ae28685b9033650aaaedc7432bb55afe3e986ecad7b064c9c148d589821aea216c041085a2352b14c6772c5110b621682b521295996128921d2cca2492b5dc4370e6d5ae60ac8fe2ad670bbcb5d442d80aa03247ef968b00aa0324b5c80e71fbe0104b59814b029a056c84d905d085a5736b5e8480885b170402a828d008e0a84020863d2b9a0904924842d28ae08440a3843b2b6a23841d78653298e11fc29f853cad7b23444719456ad770bcc1b956b985664202b59c0410a56027ab4cd4572c1b25f4a164af1a6ba403a475c15b1d89220e076875c8dbb03dc99545d382b6422a295c83111c2515a216c2b902e249245ba40559d760154578424b80d2583202ac30700aa092c36e909884970c1c84c947311c220c458e846f2d320104329847f0ba614ac240864511c620ac46f88d71032220a02ad6b301ce55bc18380af0922015485040e7ad2241ba02ac041011e11bc27f969928e64f0447088e711be238c4188653127620ac58e848108fe0534322852b01ce0154216897f0a8d039e03c80770222151c475897f01ce10b41258810885b13fc362891f111a53544168715085a0b9ab5bc437072e119ab5ac50111c2237c4718831248220ac58e8ad103a64b42b59c09b2d22035ab58c7bf2cad5abe15c95cca9170e1ca4556ad85664562b48c0cb2d215aae32486e490274b344094995882a265420756a98a1621cab53c7bd2cad5a9634393770a222f4496086bf0ad219a43c98899103e4bdab1dd63b106d5a46b489696ad4701942505691895a5a423e8c7cb0fa228dc3ae854b0ad22d0c29e802309395a8629f87b52d055a7e36286e2ad3b1efc375569b8b5a175a805c2b3056a402ab4cc08f2c335864a3956919fbe2bc4b4b850110325a42b4bc0d31d755a561f98146a977194c46f88e30902490441594baad0718bcb4156938992175ab1ec6492c7a4982960c4b525815a46a2b894191be238c920882b1281152631e8548ad1f47cc0a4568d8b961d72a10d4210a415a2e02096898a022632b43c0d31d4d5a163348781047d259e23a8b470e6e4fb42df89669413154c504567582b61ef42ed565b8b8205c42f9565592fa2c72b1bc4ff28a957b627f898cabc31ed4b4155938b8e57b2aaec16b2c09540e21883ed074552f63c9839ca89f100c105533388f2084c01a45b78d9a16dc439400b8016424a934c09f0fd720c4ae244998efa19d2005c00b2cea12b402087eb018e49a424c94b510622384a81965b0a4512660638498a4d3002cb3a84a70fd6031c2568f1f2caa0104a5a883111c25784291510da4d252d23f5c00b01361fac06f482d89fe564a3f5c00b213e20b43f5956f26f60104a5a883111c220dc4f494e1221a131427f960123154436020886fa84a52d23f5c82d26f6002c020909f296a20c447087eb29c244923f5c82d0a26017c0058041213e52d441a82ed106e2834156809b12b6043c3f5482dacea129c84c47eb88aa58dc43783148dbb2064047846f09f6015cad6944f0fd6191441686dd11c2237c471955d297a132c46b882b0a56220a578c04111ab5204050482d919a235446b882d2b122bc4ac5838504424cca5c0c8e111c644345c0488381625624ac58385049e09d42a388f311055a0e0bb85f0ad030a948bf480f81ee04644079486acff) (ReplayFast.packedGroup 6 0x20c4955448d809219ac14a848d047e2ee452557c789f6523c4a84b0b8aa22c2abe2c5bb28115f0e0c493b38a02014c9d99476af8318f413392c0acd3142c048924110e6004497a543d88e259a2a1ad435106e20c429f89e911c250f2bdfd2a323495a2e253968aaebb0104bae57bd8966019414a866b14962eb6ac694dd099a2eb2bddc12912b55ee625f8a7e90b7238442d88deaf6f062462057b5807609bc03c57258caa5c92bd9c04d20d15ec643281a0af5f0314005544b84de512abd6c6d726815eaeafe800a995300f441588d119525122a95c9e92a555ea646597a7802e41a2a48c4fb09565242bd2c2c90e095e8e40f82faaf431a1c95a979f8e62207c55845df8296177aa1cc6c528715e7626d8700a6fb14349be5681855a5a02b35c2ad2cd55906b208240a2b71c9c22087f69f73456c7dc4327864e2412bcdce3d2f363a2e4018e8aaf371ffc71f4e8b900a3a2abccc7ff1c6d5e5e19183932cdd5e566c28daf100236c24cac36708b610e44ca579385660ab48ae54ffa9fe02d2bc8c43103b523961ac87008bb316b42ec926311ca5382bc7c63d292949de29f9276af1b2444300578babd617cabc4c637093d5e1e00580d8aeef5ddc361897caaef171c04c84752aed25261658d8690b7216c9208948af0b4ed4a05578391de005c9b246738a46238448189710ce559d61569511106e20d44f49263178a1324b3a578182aa2c72bbfc16d29f556f602f95bcaefb06249c1549b81ea5364a4d53d386964f4413c4c9586f60d3a630c63327a530360a98fd897eb2fd460c83c71819317e62f8c61192a320c1df8c84992b0f441e28c94aef70abc8c757798da218ea1cdc39b25ed50c62c89430ac6311a4b18577788e613ac9f65639a4b64ebc2925311808e4c44045460f8c1e1824274438d808e09041c6829100c258e2bbac155013d5dce25584fb2781041e29d810701dd4f8602593e0aa93014caa457718d9e46c29f1d3e32b115dbe21b84310f655db60358513093d5dae0b992b89473025c28c8a3916e15da6280896caecf032418d5765857a0a3c332823eaec712d434386beaec312b4a3993af174949ae137926aaebf1b3c27893ecaebb129cb39575b86f65482bacc0c9001541a62769068aeaf12ec92350698cc641a2baac2c117c14ee627693b8aea715ec360575184ce5c36331970cae9f238446f883124822572ba6c08300fe00d24b5c96b16e1230646081deae97130c2915749a4561afaa5bc03d296d5d1e27686630e012b6e163866515b5503692088df28195d16253892cae8712b44964897912e2a62ba0c4c90bb9508e470942311bd5cfe01c84ab2d115cf6253831aad6b140401c84ab2d6a147ab9dc15b2b855ce646f85010a455cde2808189291e2b42b9ac8df299d5cce256831aae6314fcaa9572fa90250b2b96c2f50a321b3c39f8734995b32b41e48c94ae57002cb94c2cb2a8d5c9e160828f0cca573c205823eae4b1984939572385664fa491ed23d14815bfe1b4836d08cd5956b2a94ceabfb12b4216546982ba5bfa763c2b52d61015602a80fb213125f6275855112fa4d6a02ac05500d623bca34805500d6144c27f80c9095e127c33b95fd1d8d51a6035805511de51a2b01c32d12c551a602a806b0a2613fc257849f0cee51a4afe8f56a8d351a4a6788e110624efc84d5469807212bc36284eb15ee50dc2a8863d299e23844188971163a02843718159029a0acc3da90852b0e416a4bec97d28d1343e0279364928b580c2f940559a1e03ec4a290bb019212b402a8f9c928b425c03584ff0d8a032425680550a42239c49d894526ea19dca4ed49d1ead5c86b2b89e911ce24e2b8fc039131958feb1f88deae3b129c21655658d8a5592b8dc4d90be9237646e88e4ae33032477b50dd8c7a4372b8bd26121015c56253971389563bcab88d3631de53c5e9b18f16ad8b4d8c84b40fb818a03eaaedc53f29454f5e4e08342a79f136c314856727ad418614782bd0cca1d0cae795db047e1b043e6951e81f73d2cb6280c901f63aec02084a701920154837960d279e20c43298b1d014212040a58159029a0a8431e909f051e492411f87432b9e4f344e083430176050c83095db20cd5ba63de85df24c6239429156c5ad8a3d2a9eeca3727b95b1607d906f1a1e5b14b2d9096ad8b12ac28293c12135596e335943691d719ac25d86c081f723ac07d8f49019241b42538055211e3ae4b068041094e4f3c84588310ca62c74050848102965ba4150863d2d8903ee07d88eb2cb6129c9308f58acb703247478743094e010ca39813911c2237ca5b82670ca6235c3c9878f090256241ae863d044619dc6fc85970d7552de02b84a711c2237c471865311ae20ac240958900f218f433b82670d7103ee475906f01f6343e0648eba81f7583404784a7008611c402b93cf1062194c0508d0f297e1204413882b0c96087446b88e310225754ab680fb26553ade278965a91d723ac840497d8c7a52da475d09711d63adc4be8f7305660a848938f159e2a554a4beceb71e8e12ac01d897cae1b12ec35d4eb780763adc7a584ab0a0a4f04159909b2c3b1544aa9909e9d6f3adcb8684ab00ae12ecb8780791eb2099cb6d95530e86198c7a785510d823d540c2858d2c395c3e255947aae1b3adc25586c528e65594470863d12e250dcb538f549d6f))))) (q (q (q (ReplayFast.packedGroup 6 0x60941fd838f08b20a14b5f967e98cb1dec03f8121304a0fec1fe83e707fe0e3c2cd858906ba011c042924930626074b3f8435086605043108a63197631d46329197189f0c246274dc789b2136cc0f4d939b9e17546e34d4d80e204ba65ec00b23a1139e72c8cbc84a731946d185d51b2508d66a68c50842b139ca7a403589ca137c01a421184221b02041ccf30ffe33c203fc235010260941fd807f040e16642cd83ff07fa163c11a838d30a6137cc1b80830d82531cb8d85c10b7660ec35e981b25d64d8403d803481070e3c041829504a65d3410a835cb0a708d403f8207304a0ff41f3838f30a60514314979ab0a701fc314985284b710cc12d585380fe08d42cc859b30a60a6c1a086c0989f317462d8c53186e313c37085ff2381614e03f983b046a60941ff83fd040e163cb8d838f30a611ac02f8433017d614e03f8207304a0fec11a94c701b55e6e21a98692f3560de2e085bd01dd5afe04095b5b0620d72a63c0451b0d4a660408d8730c948d6b3592a4871b135427285f4846b01fc1039836845f28dcc0f4211a46a1ada03fc121304a0ff41f383ff071e17c48b6807f025e152c2ca859303da116caae80ef042208bc11a92352cfe614cc2a863b2be5084622d967f07f62a1c2318211071a606c35e438d8d82267c3a2407fb04a0ff41ff85f122da0fec023807f05030a04c18407fb04a0ff41ff85f122da011c1fd854b071a139426f85c10b7e03bc03f94c6871b60941fe83ff0be2152cc0e916d07f60f9c2f984d5099e134c3d99299028e0514017843507194a66023982507f603bca6384cf09aa01fe023807f25314bae54380bf25d50486c1283fb07fa0ffcae381212d7e13c42c785f2824360941fe83fb30c2248cc2f812130cd248e022954682430e3cc1283ff07ce0ff41fd8923303a618409095c72b72051421a95b50c3a0734c34c0c908d5619ec1283ff07f6248cc0e985f071e56e4ae398610242619c381834130ca10cc2355867886a56d430e81c8b0cb036c03d80beb0bf60941ff83fb12466074c30812130bd618e08380ef0a6e167a090c45b024161864919825306e116cb3f585fab8e56e4c2f84351239617e1c7982507fe0fec381874330ad247648e8630924760941ff83fb12461d0c3814923871e0db4491585d899e1384384585b89da123ac2cc145020d615e103846ab0ab13542678252b0a7139c27082529153109c4544b2193be2c8401a54fd89ae53f2663ccc5198e330ac28c77b06b5613e6358c6d0ffe31a2c26c7650ed63362989d31330970e1c1268278b0930e1c946570186125c02c23c2cf0159611678484ab23d1610e1038468b08313d4380571b899a5c6a72cce590baa39bac1fd7af01b96096c12820308d13b5e76b8e9b02a63c326a6cd4d0baa3572c1ec4cd09a2188a55acab5234508563aa82148c7318e425a868eb07707b421a81c8b073080cc1bc38f025d60860f69820998f1ffc663583599aa1ffc66b5833840604bac18c211048160be26784df0bdd60b60a88ff4b04b6094c0ac38f040660b2977d2ef302a3d3ac16c4c1025d5c06126948aa62b0934b8083870eca4c52c15c68f0d7960961a09824adaf134cb6b58298bfe047ac13d2210d81609618087850ef6080c1cc86c0b04719943605821886a6062c0fc53d0f661d72c0ec4372cfd606e21982612cfd60669c981c4b02f26a40975815a5de3d140ab8f549abf1ffc6af5393a7260502c09c5d516c1501621883b29977310465d85ff198d47ae3d3940484af47ac15582ad1f65094e12b8252911b22e444655db894a576ac08c0952fc5603e37887dcb01b1c9c17e580b8dae13a2956c56d295628040da92acac470b24120549189f600f425480572b52524447088df11c6194c46b882b08fe1b1c03c854101ee0e14b118560b013207c94758078d9e13cc0b785c105861cfc01492d50e0d4ab695692f72cdb048cb3657398a02062405992412e7160160c9937cb007043c2d3425384a600d2c00c3c717795ffe3d487f4affb4d7481557fb84aa0c0a92fc0970a32497aa4cc6290b7615b4a558a0129322aa60368aa8aff348f405153c589a64f12082c9c50886071c0e68ab1020a051a116c5e9080a1f72113c03b00e9001e1168007044d5fde3a987590ce95fd608097f38c220722bf8c36d06ce0a7abf7c50110b6515a0ccc0530a0214840cc93f2afdb13ec581c08f16055fae9c193af2b515fa6367851524d95f9e0a589e4a87f50fcb9a57e581aa2ec2bd3d7a729555f8e02697ad09de14549c35637ac6e533abf0c05729215c8e3249722afbf1a14bbc57dd8aa64d6abedc4d1270f11cc9c39340af5b134cbd657d985f22dc2bebc5cb0b922cfabeac5370a6a051aa4fd77502aa527a946c24d06124a32bcdc43503ea07326eec427253d08ce11993289b4b0f7c1e68ddc9b37136426d87b299d7366c67585ff1b493a2e1df83d907a237aa71ed79b1c7a3a2c72057d395f63e62be8d56d275e4bd2be7d2f5275e5382be6c06b2c8e037a92ac03b04de4952bdfc0490966019404550b582b642d2a2ed45d2f7d5e6e3ef979aaf33200cbcc577b854a5deabe5c1d101f5092e141824a928f14344a357c58c565f1264ac77319292ec62148bb0adeb0104b7a564f836a593aae7c2bd2b9d2e863228ba0a68f02649a354e78a12539abe4c83d1773) (q (ReplayFast.packedGroup 6 0x5c6cc324c6b82820854117825a98d316643db820700fe60941fd83fd071e316c95b8583025e08ec33284e7068211ac21a807b01b62dc43a24c5d86824a6262dc2350d7d139e0678d87015a11ac273863098af5b5ca8c408181021ede1c7820714c50206c1283fd01023124c1283ff07fa31fc1f38c710f3608d463e8761040e0eec1c78bb1129603543db830708d6106c1d347b7840e60941fe823518fa0ffc63f8761071e1edc6a693168f6f0ffc1fe8c7f049260743ff8c8081031edc2c78235304a0fec1fe83e707fe0e3c0404c4f81aa4a82040c2070776313c235841b086e02041848c5b18b1020662b8c5b19b2328462c92a1049a22f444882e705d202bc38680dd01b61d14040954698b731a462d87ff18b931a66348ca31972336cc268cc5176131a63b087ff194a2ec4abc92a098af60d46694c4f87760d046698cd518ae15145d8894b01aa4a8464f47b7846a60941fd83fd07fe0e3c3db8c4f0682319a627c20718d631a423584370ffe31b2531c433065211aa48ec433065611aa3dbc58f046a60941fd83e707fe0eec1c787b71b5e34bc6d98d971afa1d94103834108d64ba421a8db719e21e7462747b7846a60941fd87b7123a36b453185831b39298e11a982507f60e3c1f38d7b0f3631dc10383bb122636d467788a9117623ecc14491d840e60941fd83e7071e24746bc87ff18a635fa48ec7b7304a0fec1c78a631a5a247463bc20718a70d049744a638f361dacc1283bb14c6313e45488bb265e2ec61c3878c94c760941fd838f17621ffc5314bb1840e60941fd838f086e2224235834119d9298e1038db119e6244e21a93308f6f163c11a982507f60f9c6948d951aee0e1c3cd87b70b1e60941f383fb1aee0eec1c7981d0b0622241248d9119d2109c45480ff2c11222610386112f3604ba411c6110c611c86a92807e8a8b1d943b08e60850b10941d3428197623a22129cf9f232a0a948a9423580fe1a8cc1283fb07fa0ffc1dd838f256e54942ca859b0be2080c097807100f60a14140809b08d610cc11a90a91b9a35641848d9e846b0e3c2cd8595256e085ca928253046a151423584331b260c24126827710fa222415b45458b361a8c6604281871e080cc12807f256e54942ca859b0b1204bc03d828507fa0ffc2f8854525d24adc23584350cca19ac310828119763f0490191cf23fa59d489e4545b04a01fc1c792b72a4a080c097807b050a19949b0428588b20ca4b3f869324f10a06b5f8f5084b7298c1428f9e81071eac92e407f81061654041916d304a0fec1c7807f08c61164097967f0243011c140407f810645b403f8121304a0fec1c78203073215f4097858f010260c4c0e825b0e423e7c85490cf055a59fc21a86210a891c8612d982507f6080c041839922da0e3c0978081306249242c7857d00fe0484411981d07fa0f9c0a086210e42244c5318cbb21a659d483d4913b03a18841fe828519763e82390d0710c423d34855815b1975096ec1283fb0406020c1cc916d071e04bc0408241006660c4c0e8a8712264924038858f0afa1e1c03f812107fa0f9c1ff89e5015a03042ac84cd09a26084bea862704b61c8485490712032417c0a897b68e43426c63b872120de313c0a8905c989f314c62786e118fd1c86390907d02a241aa63bcceb23821ef46d14c65a35641d40a890628e43313c63a44e789a2133421a84370c4d0a167a381511e89084695282a71f09020ec1283fd07f6048403f808304220ffcc0a828504a646f2142c59b0e410846041838f040604bc040839900fe0484c1283fb07fa0ffc108859b050a16242738435086e10cc632862118ea32ec62791e28423020c1c78203025e01c4c0b83990422605403f8121304a3d64067872107fa0ffc35e981b235e319462992eb195d31968de82351b260c248564721871e080c097839900fe0484c1283fb07fa0e3c35e86c130361c82273c77b2b6a59fa041c38f040604bc04098170732605403f982507f60ff41f383ff01061dec2cd82850b120d742359249048210d421b82130c42371ca0d84e704a6151667590cc89cf0e3c23584330a8a1b842738d551b960c248ca45459cde0e3c23584331cf21a5c72e8d5d1c92373c7338e7506124aa2041c38f040604bc03898170732605403f8121304a0fec1fe83ff0d7a1b04c0d83410e42020c63b85451cb208d437082211cfa1d8cb808dce8a8b15146668e6d1aaa1d846328dca999b397c7428d631ba61d9463245458dc2151472a8d691bb6398c184847d239915162a28d5c998b5f944a545458ec608841c397010f1a37246e1847d0a8931de62986e11989314e6298ccb199a31dc3b08c65849a0c2498b408387f60ff41f383ff0776094c974984f18ca36843b180830f1a0e1c6ae891d8ffe34c2390c34104064ba404098570c621d1421a95bd0e42036c48e84d10159020e0418d970f6f1ffc6cc40838106363423e90bc8107252c06a87ff0f6e11ac6bf84351152020a632cda91b4e1ffc6d54211b02a01fc090982507f60ff41ff838f18ca080c1088399302e1b041a094f4ad7f42f40ad9074a9eb4ba4c27809b29ea056c9b09074a9eb026c85e936181be5d6406d52eb88fa32da108d81518ca048484f838f304a0ab48498459068208422a2c953129a24644bf86510e9e1512632d839050a04a463242858ef6) (ReplayFast.packedGroup 6 0x35a621383a90342219c45f4d65886a07326b1c24d061a09d26acc44d05460c5238dc7e5166a1c6c26486770c02156cb514d558a0202cc6a9d3af28ad354631494991ade400a6a7c90309964f6c2ed4d4d8b5a4eb26a2c5c7028534e62d6948292530ab452089291266490409d925b000252d2698c0650972022a697c2a7231d34a6255910e99e71404256945499e314e430985cc99df1e6c4544ced91a2238cad44cebab8251f2674c4ad00a632a441f945e99cf142c17087e50e352d6601e8b5928911a36037868d093d339602994491076496a66dc9e919b3239ca674cd3897e2bda447c86927e61484a49826904e2237c92080b3085603d44474ccd8d9e1cfcaec4cc5856629b2661c7c90eb9329604896a88bcf10849268ca48bc3179c2f04cbb87061d940eb93fb259e0d32558c437156132e6c3280de995f1d942948916994b1db41ea834a99030e443bd95a1265131f664a92cf294931de2e2861c98d7102c9764c698bca18c262ec0f70239316e1fe95b2989f07fc551c0a9030929ce3bd951e93b31dec1c8835c8217042c8e448cd87fe119208dc0f70a52158c969811a91871dc4111948504f1221e1fc938e8e435ffc4f887068ce34ae4279867120b24ed42f595688cf714fcbc7465f859605e432cc7d32f15194600d81428be3140427f8f428b3f1ed4717454585863f6a29dc53f135114de2d68e2e89ef05dc5a644e7a6ca005c9bb4485897221aa22cc5170c5606cc53943a585c21434a7f438d895a21a2140c633123e243c328427789fa263211dc4fd0a460e9430142358c32110c08487f90eb615d2118c8cb002e12c45e884d30dae12242458533167d04fe256803d00a6140429093f3292621a446f824d070a490494680b310f6041e21580f5259103be2569492806b0e3c01a9832813b184c55840818e6a1fda03fce790ffe39ea03dce13026a347201ac129010208d403f8785304a0fec1fe83e7071e0a0411d808700f600d404a80ad019e133c268846b267a10d42738145020e167a01ac0350a6e0d04c12808107f6367a01ac0350a6e0d04c12830707ce0a041c78a63042e02041ff83bb056e221c73c8e11189e373201ac5370192609422c83e705020e3c531807b010e0e3403f82310e42020411a863d07fa0ffc01a981d04ee18dc09f85f10aa244dcaf9853f0afa133426a84cf093a1a2499e80ef030e121404e9097090623349208fdf27064262242c485218658dc8604485808219ec241413f8462096c551939301da00c432c853b039a185430d87a90c3213a42cf84850cca13da01ac5370192609422c83e705020e3c531807b071a01fc118872101020ff41ff8035038a60840e6813f01da14ec2a287b30afa5b5c4444035846200d4077c65904b603bc2a585f08cb303b40a285cb0a771e149c582768a6f01ec1c78a63071a6094140808100fe1e141fe83e707fe11ac21a8437006a14ec273c53709ce03ba01ac23b0462050410a803504b613542f9438d871e6094140838d00fe020403d865907fa197a35fc47708e6133c2f985588cbf27644ed933c8cb30f9c3c283fd0a6e03bc273846b068233022a2cd9b0c39139e21a9605028a15642e5865e871b0e3cc12828100fe08ec040823507f60ff41f3838d012a02b4067808700f6133c268846b0b3e4cf421a9858871b0e3cc128281042e1c84040823500fe0ff453180870b3e0e3421a845913b2139a10ac23b04621e1410a453b810208d4043859f00fe1e7c2734215a67a085401a822e89cf01ec06d986512c656f426b85750a764cf21c6ca6307fa11ac1838cc3196e314498a8c74850301fc1c792b684ef59fc0308264845f1ecc1d0408180fe54941408277045e081c2c7823500fe60941fd83fd07fe0e3c95b8583025e085c11d84e70b320204b8d86292f361afcc0d9865060e11642a24081871e60941fe83fb00fe081c04092b70b0608ec09784e704b619642e3979b071919661c7982507fa0fec103858300fe4adc11d812f09ce020412d83ff07ce163c13b822f042e051421a846b060e1516b3f82490a8a522a117c207010208bc32c8889a136056c8374659871e60941fe83fb040e0a042c1807f256e08ec09784e7010208bc2c783ff1eaa353c2ea8d64871b166403f8785304a0ff41f381450b92172c9c58c5a845f0e3c1038281304a0ff41fd858300fe4adc11d812f09ce0ffc2c78081071a09dc3c283e72dae18a4bcd96050cb228dc2fa84cf045e03bc3ad9275118635144448f60918741740a6906e845f1e1499e822f086e018232cc38f00fe196495b4889826a33943ff8ce685030e3c103891d0102163c03f982507f60ff41f383ff256e160c097823b09ce0a04b8d86292f3631723dbc6650e890a0612d86311226504a13bc0810b1e08d4c1283e707fe0eec13b8d691a8e35443db876b0baa34e495088bb1186160ca438d5284ef01fc634869100fe31a40408207046a60941fd83fd07ce0eec1c78c6b08d659fc1838249256e160c09782170476139c0388c7704b618c4a098889050209da63bc07104920eec314868904ee1cbc140c87b01aa0a0470f438d871a2a8a635c07f18d218dc3db8081304a10d421b845918d531b6269848898d7160c103858f00fe1e14c1283fb07fa0f9c1ff838f256e04bc118823b09ce01ec6358c6d04b60514076968c98db))) (q (ReplayFast.packedGroup 6 0x261c4c28c190c1f1c7430780ab12d6036a4b9c20324a503f603d83e9068210dc7a780fd06fa0e2460440fd8f521eac3ac807b080610041f483bb068210dc7a780fd041211ac3cf83690726301c1818973261230224cbd2cd069925ce429894fa61233da429c1d301ea05ec6f58761129d0c0e6418bf1193a30f4626824f0ece1e344fe894b0446041c64d8c710dea1c9c3a240fd80f60fa42008c991a0230640e980fc82f71d9c50740fd80f60fa41a084371e9e03f203dc341086e3d3ca38846512e61f6c0e88209040607c41ba895902f61e8403d8e13181e03f66138de080f730040bd87a10f521eac3a9875b068210dc7a789830fb6265ca38820303e22564232837506d608244b980fd00f657fc3928cc9168d01ee3d0879503a217e43f787450db61bd403d8c59188a332c6488bfb049e088c3198771182e246c327407b8606347403d8c2b0cd303d46b44303879e0f1c70040fd98020d0421b89831e9e265c232836902f61d643d587a9180e1e843ca87db28e2080c0f8837506d608244b98c1b2bfe19a42fc8959028a074461786170a2e1d1418186f50d7a12944298c0b182a463c5ff81351ad2440c7fa80fd2c7130561e783c71829302e5f58bf717fa2fbc11183c913f9214e4298c0a9863093c1288c48982f03d4a6c4c0b98ea31046058c8890a7305c4298cf91a260f1c3a54c1786c6093c1288c171a6530be2fc84e9142e29244ed8999049e214a60dc7a10f521eac3a9875b0e4a33243f78b4789d22d1c2ba8c118d7e168a600c341086e260c7a7899708ca0da40bd87590f561ea460387a10fb651c44ac8375041225cc7078c010e4a332460d84e898030d0421b8f4f12e6260c3ed947103a2082410181f108ca0dd44cb895906d205ec3ac87ab0f52301c70787a12bfe17e43a286f9183613a430b8517060630446008c2f18621d2c7344c1199f6304469f4c2f98024c2260dc9e3178e2f2c56c83cf2611301e38f94010d1e11d42878c0589d219a637c874482f70d0421b8f4f13061f6ca38820303e225642328375041207444b987f922b61fdc2fc94130e3e33243348e0f180a1bd40bd88ed1aae39cc6038c1b079e0f246464c1ba34a1ef48808d19026a32fa603ccd11a4a375c7a88c3298030f1c1e48cd08cd30d0421b8f4f13061f6c4cb9471040607c44ac915b0fee33243fc846506ea08240e889730cd2301c0bd86a5185e337c6008d47183634ea617c24f181e30bc7058c1d1b7a01cc07a842b2a4130be6138ddf181237ac03980f50ec24c9c3c64c279832306e07a8c17942a4c6408c4c0f99ee341c61e8d0907c24c22603c70d181e301c67b8d071a0627b4111891f259a536a603c24f0e1a301c70b8c1d1b7a27b407a8c16980f1c346038de313da1d8cb254c078e1a309c6034c1788563dea603c24f0e1a306c603898713da10ac4e489270c2622d407f8c16984f093c50a894b258e041c4f68dba981f337c6008d471a7634d4605c76704a2041c9734c0380865082334c437263e0d0421b8f4f12e6260c3ed947103a20824101846506ea456c3fb87f90bf2265c0f8870d185e300c66482d3059e029c4e88c0b139200cc1d086691b35302e10b824f084e17e4309808318161d7c3348c0f184e03d4964889f069d303e607842701ea22d41b289271202219c33e81a10e9e04d42b08c869817093c4f6892729b203d407f8c371815332605586f905a530de4f692c71296247c96682230ee20d2c1e38a1517f5300e6ad8c51180634dc1288852985f30bc61b8ce319923372617cc2f19f234743b38c411a2e0f1c37a817b234a347c1a687bd114e217c0b2809b05a533261e39308985f27b448f92c7259a252c61795a719f930be3b8822306960f1c50a8c44980b1fdc38f87f90bf2456c7078c051a46338467d8c431a42088ca324c05985e315469f8c051ac2600407a92d6985f30446bb8e83185e37447a88cc89aef109c6bb8dd5199e30c4126980101ea49326bbc2231aee51945fc4d77884e03d4a328d7718f130466dc8dfd191a30447a8c24d10a53d3e1c583fb08c93d1613083729d0b1cc413087369d0305747a74e7f807e0abc0504e758a02216e42d85229cdf107c126837f261d39b63de8dce9ccf1b3c39e87309cc716a42d0878f23e13986080983a9cbf0a947cd4e5d85c246c272cce55246a3e8a72ad23504213926a958bd49c73139492f4e1fa95a52626edc2c70e0528c63628a309ba716fca0885f49aeb14046ba4dcfa96621ba6e5ce771cf220147194dc98aa25a0a6e3c2050115370e32493852d421baa6dbd425255536d627e886e90e71cf49f84011a4821b14439801124b536ceaf995f50a96541a6d4cb3f286d155e27585bd0b7e2cfc24385571b5136b631785bb255936a626c84e3146e1a146d4863a9b5713c43e991392be617cc34284d92ef236a6012849e9b4f39fc74088051c71368e39f93f08a9f28dc2a78899281536861b58367039926c61dd89b118bd1bee37786fb09d1315e3e98c5689cb16f427284d92e4936769c497e89b370e2c1c982429b3336443834d979b220b1cc2e4d95ac9648726c9c59b011536463e487cf074136362d687bd0bad21e6256803d10f13396137803b19c935fe0b682bf13c935f627980ac8a9301043e995190e020a842a44d7b84a21c4c90e4d77849a35be45a89571429) (q (ReplayFast.packedGroup 6 0x1d2c68a836386c2550c44f42638e9633d208ac37b084e04d407a81a110c2045208ec43700c21eac8ad8ab10bf2184c04181d1068225cc03d840107763d3c08e8c6f17da1d2c639411d886e01843d587f70e3e020c104807b080232fc07e842500f610040308ab10c2610dc041820903a202e41a0897308060eec7a7825104c604745fe8bf301fe0d8c42388b91bb90d8e1a0843712e601ec2008f4f17de01845588613010608241bc836317d5047608e8c8886c71acc4b0411d81ea0dec08e4263987e2fa461d80f72eb502ae21b807b0106118403084d91562184c3d587f70e3e02ac38680b922b6185c20084030b8e03f41a0897307763d3c06c82c520ba098c37c842706c631bc5f68c7f18f20dec07a8ddd117622bc124829f18610d8e37c83a717fa2fbc5fc8bf31bba094407f88bb06c62484351921d17ed0e9e1d38c93191a1e6c38e43a786f603d421383a719a21e6c3b6860f1bba333c45d86b10c3222ba1d3c0f5084e094460b8847124e22e433e874d074d1be661f8be9188630ec61c8c4701ee0dec12884252c124a7a131c1352132098c46f924127063f7a131c9391d7502ae97b84a2814f0d9447f856480c3018499c826280c30d0403d8083086e3d3c1dd83e90802100c07e80b9014e02ac230806101b2185e21b87490e4a53ba055c2cb01561d12030c083019a10dc03d83411e9e0eec1f48401080603f405c80a7041225cc21b840308c21e24030840112b6185c37c82d08c2f256c2f986170ff21cf416847f9886e1fdc3a2875b21d6156230bc4c1086e16a42d086b1252e27249ff95ff0f52185c27447898ea61fe43fb87250e7a57dcaa2878890a71e6c6b4479f826a35a208ec987109a04723c4c289098251023a4d335017d1c7638e8389070a32443588c4a8e3b094460b89270cfa48743a48c8b0c1e1a8c648466980e60c0a307c42726990d8e5fe8bed17d22fec6ee842504a20df4b0440ab812a02ac4e4436186f654ea131c341086e3d3c03d83bb07d2100420180fd0172020c053915b0f520d8a053c14504120d0421b8973099e17cc05387f70ea61afc50b89db174e04d4c09906682f704d433440a78e3e1c9c4cc8b97142e2b4c5d38aa701ea0944213837b249a54ea041c0b9068210dc03d846b06d20e4c0bd80950596029c05587450e4e1c74041826306c1182623f804320da422482d977d1fb9098e3048ab081070d0403d817b059610dc7a78401080602e416280a701561d14392871d0e4e1c7c04a846b072e0e4c13186a50c1e137c55887ab0b8e4fb426080dd017e5ebc012863b01061e243cf84bb0c364294843826f18a11e7e7188ef28c33093462a460f8e3a1c9c21b834108d60e4c1b48361939228e4013957f01b9098e1a087450e3a1c9c04a843708d60e4c4b98263013a272451c802701160372131c341086e11ac1cb89730b4d05ee21b834108d60da405c80df01b605ecaff82fd2b7905ee393896a817301ec20083e9086e0d040f8846b06d6228c0bd80b9303235940188615139202ac06d40b982f61c9c0f88437068211ac451839306ea0dac07e897300f6100c20083e91e9e02e413187f90c2a184430c95930c1e0d84393871f139217cc239861b13c6275c4ba89bf1862270c07b84251add186e12d82cb2f5e3192307c43706823d3c03d83e9080225cc0f8846b06d60e4c0bd80b904c61fe4308861511460e5c3078ba31391183e05c8437068207c4235836181561be406f95f707260da4abf43038ee2088c9e942638e4a1c743d587ef0c1e07220bdc1f1086e0d04235839712e601ec20184012bfe1fdca33817b0c2a18643a98c1081fb098c07e81f1086e0d04235839306ea0dac4b9807b08020fa41dd8f4f06061eac3d48361039a072405c80bd0c1f051c263801b005e02ac37c80df05a22a540454361868210dc07e81f108d6098c1ba807b07d20eec7a787ef02f64c2455f43038ff218445a34263886e0d0407e81f108d60e5c03d83e904c61fe43088e1284c701ec1dd8437068203f40f8846b06ea0e5c7a783e91bd2100c711876d12e610041a6889f258e2c241c98d4711460da41b587590f561ea46038e1b02f61c343f789c913da07340e480ab1c2e02e40a380df0d4a006c045417b8f521eac0f88437068211ac45195ff0c36301207ec07b080610041f483bb068210dc7a780fd02f60c0c6f48b091a0e32847118b0706f6074c07a953b113e229c522811500e20d843ac87ab0f520d8c6de89871c361c7ca008c0706d2098c3a292e92c8e0b2c06c436386821c9caff87450df24d2417f4361a2b61fdc6de871f130e386a181c17b068210dc03d840307d20eec7a783030d461ac4357860f06c60d8407a8cf719be33fc68180731185183e1cb86af0d621a8c1a092e9041207446f088530f3e183c3b8876d1c311e7e1bd879f1c0d214e1bd8d410f3f4b5c5de460f86f6093c039811d27a6213c11192cd2a763862181c6a30d621abc34b8d431c1237946828e1d1c2a01cc11180f52c5905ee03d83e9068210dc4b980fd183a0e5c9748209183103f61a0843712e601ec1f48f4f01fa07441048c1907760e240bd80f5129d05ee1c4817b1bc103f621b834112e603f43fb871f22b61fe403d840308020fa41dd8f4f08d60dd41c98985168e1e7c181860f10a6281a5a3d3091bc1261e1288106930b) (ReplayFast.packedGroup 6 0x1eee558814b19a2338c1ed8bf31a0633f434b86b10d46426c3de87bb0baa2b2c5b38a4316ca0ddca9d86330446594c4524cfd88ea2dac5a785d519fa4312681c14b19c6007c0138d03169e2d043588d929a07007c0138cf90116166c680cbf319ff2e7c5b086a319f711f45c94cf997e61aac3588c31976611f45b54ab1829633446718bf309c2133c26b84750ef627645398ccf0742131c12d8ab119f2431467d8b9f0d621abc6188b4119fb12a47624cfb88ea43144ec8bf30066007c013859b12b63b1425380b104ce488a67cc7bd0baa05545b5906b0d46365a558c4cf0296333c53989d91eaa1ef45588f5899ef11cc23b8cf58f0e15620e7c14b183230b465f844717ee2fcc26f84cf08f211cc23b84750bea1e1c93d8b090c5e18a42c7858b134e2ffc0ec90d9039e04d45129467038e1cf4bd74cf38b1e305a671c58d18f133866198b1e99bf541c5394cdd8eea303a668c4df099e17cc2c685f4999f2764a7d8a72999732b458f4cc98b1e262a65fc4df0062051c6248142985b30b4402880317cd32d6ac189c4980f00cc00f8c07048932b65d588031745328e23c84772a0d3286019801f0d461ac4b204c9d892616045bf4a65951229a4517838310061d9c61e8a91150a0d2c94088a514ca4d5c6b14c9b88821c9c1934c9988f211cc10f822115c62eec3c2867499231de42ac4c8b88f211cc6454c8d8d462f5a645c7770ce9321e23c84730cea1aacadf470b93ce0a3c3854c7f97a62f6c3ff8bd698fb137c019802709ae00c430f810d25220dcc910899e98f3137c3bc86be97d300cc00f877d17d131d611289fc98e75bf48d74c71851e56fa637c4332d753196267801f066a02b262ccae325f22f7a62aca7d14922a9c569871d174d31465848a251192269a626c33708d1310e267801f1885312e07a8c7c989318444e24c4797462eac3ff8ba682f7285c4ed8af902f62662622d2ef13cd310e0fe80ac987f1dfc2ac4c218066007c610472388f211d43919228987b5bec10f822115ad30e65898c390d522fda61dcc3917ee1aa45a74c398d4a1a8c5ff4bef97de2d5a61bc6610cca007c01386a50dea022c208838f06b930ce5d388011755306660c8ba69863007c0139288983b00cc00f8665048508ce1198c1c985f0e24ad34c2d97c620045ef4c2b98322014400946717c5309e5998b2f0ffe2cdca338b1e984b407472e91909847308c8e384552269308e226844f2255307627084cf0d621aac3824c1b94aa0e4c5954c19900a2e8a60bc9a7100a262a60ac02709ae30460f880be84ab0da4938408184aa0202607c7a10741302e27084d70ff20e4c48e873a9307260c3fc81fd082d30265a98b570ffe2d6a37cc6f9153530166028a5c980f1aac11e4c0198022f2a602ca3b100a2962600cbc7100a2c9a5ffcb1316a620145ab4bfd97b62f4c4018b2a97f729541118adc97f3138426f83972ede119a5fbcbd717a620145954bf388e6425a5f8cbdb10022f5a5f7c07313552fb61c9832297d7007c013931c87eb137c1fa425984b21a3a5f4c78104852ef69a98b16877f0efc53783c515850efe1df83bd14d12e365c68a6b07be2c325c6c3c507922a325a3c03d09f321a41358273007a33cc23f848100ba140449c93e327e6237c47189ed05be490446b882b09f2249c5c68ad0964b00cc00f86652c452c0e083887b04e9141e2838b02960f18f4ad14ae1854a2632558c6651b2d2a563328f649473138426782c11b31283e09194bc940f490c53649d793962bac1e78b329393145c04b85c5301520861b58820937f32b41de83d519452616275855128f10fd6018814307ea05224bcc03125a9140e281805d032602cc97d886c92c30574b6c494f807a12b4ad549199a9e2382487c7f1272119be1b4835b0cdd1d2e0d2960e8c331d2c30c815902ba3d5246dc017003615a429e84d90939230e50492f2914718bc06b48879b3a13b424543a5855a0e941708001221921862588bd090a725c448187bd2d262f12423c7a115c11fe61c9833d25d11e260e993fa8ee30d340ea88128e9b0ffc1c5832b2cdd1d2e83c8f468e4b0f041e98de68df32aec4028ab68c33186485a8e811f6d186683c8f768c270e244bc881c8c1f03d421092c886930e14ad3411d872e1be408e83491b8a10cc18e846a8693047437c861318460e5c3078d4b070a394c3518697066e3934727846908d6545c1f483fb086a32d47068df71a2260044c3889e823b183c08e432388660c8c235411d872e1be430c811d1b1e184c6118d4b070a394c351891d0d2e39346e28e4f04424a341a4863310fa395c48787690dc2193a38ec76d043e1c741a54349870a0ffc6fb821f06921c769e88114823b04742344619877618641cb83bb0df2119c2188e0d078a51c46c746f98412392a30cca731bed185e1bd876d07c2283a309c59b1c95183e3588e528a0b03dca52413d827a10ec44343a787260cbc23242638bd22e2208ec3411ca50456184953c81fb0dfc319824f04461dc41a5889f114a4b1c48c935713da19fc32782751ac61b14282830f164a236c37340b98b7617ca055c20928e101ee21b807b0106018455886130f5602e48ad85f9080608240e880fd068225cc1dd8f4f015601c408e811517fe309407f879f0f3630b208ac11519f237ec09a80f510a5045608a8263084a)))) (q (q (ReplayFast.packedGroup 6 0x1e5c29483990abe22141c8834b04ea263c1dd830730850f6e27084df0ef60e843d983e714e50e66319875087230dec5f9847d0abe215c5da83610a0a29d41dd81d118990dfe3ef808717e633842c68b2b162e0c9e3518597164611f4589408797e6111c04387df100233846168bf10b2e1634351816596ae029e5b9847d1775021e0438be702ca111c5ef8383014e2eec3b183272c9609ea193c08717ce059460c844717be0e0c0538bbb064e2ffc2bf8b8b0ec6519c514842101fe4cfc5fb82eb0d663012193cbdf17e611f45b995a71296255c963928304f6519c5149373161a0c9c2bb8b8a864f03fca6c828588f211d4124868f1802094424986f90aca17e4a97427b97ee1c34393871f0df230040f4c2512439029e13d844702ca021c5f38bf70d22300460c8bdf070607a41428c0505d62ffc22087270ff6519c2fc860b14522e2c210849301fe029a13dc44702ca021c5f38bf70d2230045ef838303d20a1460282eb17fe2fcc37c830d06fe2a34256827b07221c341934391910a255c43d92c726590dfe186838306fe12b413d437f870621ec44280d512ae1e3423c84770e8e1d7c91d927b16190c9e37a83390e890bae5fb824f049a300439186f8850b1a9c5fb41e982ca111c3528bf682cb021c646808717762fcc5d3859716ae11f42c68b72810f11e423a8165010e07a414289db18662e7c915915b0d462e5c3a987ad17261ac457c8a4907860dfc12786af168234042ca899900e60c0c569839106b632841ae428583d205940438bf30b1a0bac14285970e460c842c084410e4e456ca3387fb0f2a1eb42fc859b0d620c9c0fd8421073e290c5b3899307322d721cfc47d149a2ebc4ce8b7f07330dfc127833381ee124c0534327947e2ce45a2898f167a2bbc5a4837f049e1dac07b8529083a2bb2142c2eb17e630c414242eb888e11e423b86ab0eee1a4c2cd86a317e22dac52a89a31786160493d837f049e2e0c582852901ee10741b288ff0ac6124c61d41e982ca021c5f981e905d61634193833317e2165c351832086672fcc27084d70b02519c0e787950b36165c19986930d461cd2199c70d06662d3c51f8b39168a2cf438f876b0a520dde6308b4886670d5c23e8aab149a26741998b7e86af2a84521899316ba0cce186807301ee39ba193c5970d6233e45a7432196b62efc23e8b7685d711d46198b9f154e08d45bd86b1173e29241bf824d061a1a5c35186af172e2e4c5a08d0109261654a6a8999124e2214a9f41e982ca021c0f48b9f154e285c3588a49061a2e7c3578b411a0216544cc80f500e639ba0f4c165010e0bac3588165010e163417581e90d46165c5f9869706422d945558a1b168a29345d7858106160dfc1268b7f01fe14a424985630b3623f44ce93572a7d0c863b486e1064211f41934321947e2a7c1908b48864f2a845218b6706430c2c1bf824d04424f22175c08708f211dc5f88ab31446163420f8b6b05d62ecc355877714aa166c93d837f049a0c344d18b0503ae0f0c30788c485d72fcc23e82858b2e2d3a0f4c165010e2fcc019801f004e00c42cb81e9139e1a8c590847d0b1a274a0f4c165010e165c01384d7017e07fc0f486b1050907a60f48a74850b165c5f9828506720b9e351858d150211f453b4285803e009c6c980dc83f7286c23e8a1082d32d2434d8a3e8203219c4494087900a111c01384d713d62fdc60c8c2d020228940438b090f5a271421e915b0c161fdc37c80bf170e1c7c07f8c0104a205a454481ff03d30ce405480da82d3111c616843d0f5a2fdc402895907720fc40b6816915be0ddc2f3821f06663012043c1011832111c402879b078607a460b81fb010e114c1bf8377180a2b7ca928357176e617454486e1224d021e1938c1903f60e7c2238c2d17ee11e423a8285245611041738a89064207ec5f982ff120a02a400580df0dea021c35e42e7985a111c2208bf717e6138426782a119363014187832d05fe4de417e800b231e0da43848c37025d0a161938c1903f62894210844717ee11e426b84750df20bac544830b050a22ec45e88b91122231c22b82e7049209443478c0085cf22bc0c682e6864f30640fd8a25084230b42238bf709ae1c3438f872718021be412882eb15120c2c142888d05d10bae19c80a9197107a62238805185a0404512842117ee0e0407a81e9115e07be0f7871f0e4e300412886f883df09245fb847908ea1a3c6008251049e1be46028441064d07a64028101144a0f0c21088bb253d04066168c19088e2fdc4028475088607a46158c490c2208d4a00870d0e4e2c245c38c010df2487c3cd83c304a204044d3838101ee0d9445a88ff03de31a45b741ef81ee2014223876b0a521d442b18633092630ec5db4101888e2fdc60c8c2d0c22110ca008c0104a207640808131039a0ea405788bd07322244602830d05d5076622181ef2fe9073e221923682cb1aa43dd814b183230b465f8805088e2fcc23a88a502ca2b7c0e7862f0b165bac2538bfe82cb30642238cf307b60ddca9d88a710be201460c88a50b9e052c6168cbf03b2059423a862f0c5215dc30b96eb20f615745c348a599ee15dc56f858f170e269c0ec80f70c2d1eee0a5880509be133c2fa8b6f0baa426a354c14b0066007c6688ce315621eec35486af0d6a2ecc1218b6b15ba295411185d52115) (q (ReplayFast.packedGroup 6 0x5ec0f686a330ba07bc1cb8033003e105c3bd86b104820d720f7cc4300620dfc6038e59152232d40fa41ed81a2041c0f68bdb08c611740bd8397042a1fdc3fd875304ea48841b981ef065e0e5c019801f004e0c7416a82650d26295a197c4e1099e00cc01387070e020c74349826484eb137c26b81af2a8908560f6817b09c2133c26b8215063a1cd4349870102f607b427084d7042a0c7439a869300660cbc2318397003e0b54c288242842b118c0bd839703df07bc0bd9851180d07e62568f1a83df138426781ed0e0e118c22e817b072e041c26f84d700624ca413a895903de07e40f38149042a15ec30f8c7d2bfd085626f84cf079907be231810709c2133c0f6870702f64ca413a895909be17cc0f741ed88c611740bd8397020e137c2678033003e009c01886a3066e0cac19e985d0482310c64081ed042a079c13a869712b209940a48373021a15ec1e6c5ed030509d65488ae707be5f4a10ac4df099e17cc0f78959152227cc1f197d283df137c018814703dd07b60bd86a308c600cc19b833d1886007c120985d08ba07b40fc84df099e00c40a185f3076207be10a97d325de26ea0bdc17b04ea07ba10ac21513760f3c535421587c60f344e341ef82f6021c5fb81ef0e82309a0f7c087042a2c7c0f78107010e157c59b417b820e021c0bd8b37163e0f9c2afc62d13890f9e043817b163e07cc043817b042a2c7c0f7c1d103fe05860438a0b15d61e6c58f89cb13ae22a409a88bb117e217c0b085d5162e33242138107010e2cdc5fb81ef18c505ee10a81d109be00c41f3814b0412311c5cf843700f607c44b98a7d142e050c4cc83e303ea2be43cd842719de05ec45d85f918c657fca008727172e094455343e7841207f44ed437f88620e2c1f3846484eb0d041048b9e842b021c5978209174507d621b9344820f021c3ef8275188e31fc10a87ff165e07d410487ff06821e5c083843115be1db42678033003e11a423583bb07d20fac1c98a89015a27ac52c823d06fe087c2af908320da3d244af815b055a1f12083c7ff15be1e5c26f8031161210a41a084690bce10044f58147020e29641c9869b181624742358bc7156e10d43898a25026a43d2083c82107921db41bc8681156e0934083846b086a2894081c8a91176040c1a6410786ce0e544d3953b113e041c30692c88d030de41e484330e4624745e38395049e269ca9d889f01aa4b24454860d81ee28945c3860d0391179e3ff8b090682208456f83c908521db43cb847708ea2a242f38ab708661c8c48e8bc706d20dd41c9839506fe0bf452c89a7113e1c34127887f0fda4b242fc80f70aea2e1a2f3c7ff15122c241a08adf079210a43b6879709be00c495088bb1172040c4b2837f08d610d451281490aba1a6c6058bc70e2644a43f6818b21e915765448adf0066007c52c823d083f0c2447b437f86ea0e4c1a5821f14b107d613a8087042a1ffc59787df18fe311c20f838b03ea14143ff8b0913d60d042358821086a00d451289a701ea074c1bf4505871610c41f3846683eb1ffc26f803103a207d41038201144a050c4d389eb01ea0dfc584843107ce0ec21bfc797079e22a409a879f117e17fc42f8b8702c217542bb8b6e842b09d43ef8c47010e2ccc10482750fbe31fc623808716660dfc10a841f87fa0d0440d421584ea1f7c63f808716660dfc1c58c47042a107c26f84cf09ae17d4318857f1226189a10ac41f16e6021c599837f04ea1f7c5f98c0908fa2eec3c2838b005a009c018930d256e0f9c10a441f84ea021c59987df18fe0d043ef8275010e2ccc1bf878707e2311c1c5845687e3138426f8431045d0dfe13a8bdf010e2ccc3ef8c7f15c60df43b3837f0d362f2c3538bbb2b4e252c4a692c7259a35ec55d89d52f2d0dfe52e83f116e609d4571808716661f7c63f8c47083e162c52e8bbb04462f7c3b3837d188e1af4ad3872312a6253455d9357259a61241a5837f1519107e1f88b7304ea2f7c571876706fa1f7c63f8c470d221a945e58c09049e163c2bb878d13562e2c4a580f709264b1c96487e70d010fc613a8bdf15c61d9c1be808716661f7c63f8c4717e6107c5e5878d12964b1c2828a5d049e15743528c0907e212a45f78681072a081c53187131575157652e8bdf06fa1d9c3c6894d259a2eec35e82230b3232544d5450584ea1f7c63f8bf30d4e1acc5dd847d1811107e13a87df18fe2fcc348841e88af0824235441f977611f434c8b5687e309d45ef876717622534966895326ae0df40438b330fbe311ca0b821f151a0d341bfc3bb015509d63ef837f07b609d45cf858d16d62fcc56e85810b2e166c5c18b4f134630c41bd86ab0d2629545e1839980e6124c08d42758d5e1a8c13a8bbb17e62d5c23e8399174d09d635182751726166c3518597168a007c0138475133a1a5c3588baf011629340398c9d1d8509d635787df09be007c01384d708ea09d41c8839916c216542bd89990d622dec30e86971492022c07b8b9700e60e14249824f29ae3c7449387e911690e661bf87df07b6166c2c68acb0732088c1f843998b1a16045ae86a307320fc63588a428733264c019801f004e11d413380730486022c77384930d2e2d9a1c8cb410b1a2ce213ac37f0fbe2fcc23e8b410d2e1ac45a48a3f07b62b1c13a8581167909d61118379049e2fcc23e8b410ed2) (ReplayFast.packedGroup 6 0x29d41c583bb153e1c74563427984f20e5462942798d2209e44d3838506824ba4234821507160eec55b8adf0e3a020c5444279803e009c04584d704f20b641a0846900f6037c06e8d87104602fa13cc76104f20c1c1958981155e093ca0a4279870e1d84974846907160eec10a8a9304ea260210ad2e906d210dcc0641ef83b204740788117020e2f8c5308761070e07bc5738215157a0cac48e8469072a0eec4d782758f1a08be4a692cd06c1085608381d9023a302453081ef15ce2f8c1c3876101e2045c5f9824d042a0e54117846b08ce0cdc1dd871d152108be1c38435086228b45878583171e2ec407f94d912ad0856530824d003e009c4d7808b282a0c1c1848a9101be1bd4c1f41ef81e2045c27084df0a0a1e1411741d9823a03c408b810717e607645f18321177e3024530876103de247455e824d042a2b9c3c3858f07e226bc2358307282908561118215046b163c4d74215985e01cc98941ef977e2f8c5308395071626bc5738c2f00e6088c4a986bd26ae1c8cc258abc83b3076400f802701e2045c629839501162fcc03d80df30ba60fa0ecc34101e104760788117020e2fcc1cb817b0b1a0474351859718a60c8208ec17b0b1a03c41cb8117020e2fcc08e8bf908ce10dc1d087770b2e0c8208ec17b0b2e04720b0cc3d149a28d41128a2e823b05ec2c680f1020e2fcc0b083db023a0c845bb8ae70d561a4c2c0859b14c22f3c5c789af06f20e620b0c3bb02f616340788397022e2fcc21b92e914720cec0ec8c650152500c5318c07191605820ecc11701e205ec1dd839725d20cec0f7811701e20e5c974817b0b1a2fcc26f84cf004e135c53180d7066a02fca3386112ab618c434985f518b605860ec81ed08fa29d454f8a3f02c22b1a0f7c01f004e364a0f6caab149a2a040b08ad683b3290c5508a7702c22b2a0d1ccfb16c105ee5cf80f1022e041c5d5839718a505861bc871c825f09341278aae81e3041c0438bf308f211dc59b80f1158604bc59586a30d2e07bc5918b2713160dec0b0847d162e1de493d86b115d628ec1e4824f0cd10586043812f02c2137c2678b130b2217b40bd4161825e021c595858d162e0c9c5f9412f810e03c4561876d020e2cdc23b847517ee2cbc1be8b1f025e271457583c902c22c6c11a85750b06282c1b7898b0ff650041a687271802227c4c386f882c3021c0838b3701e22b0c3b68bf7165e0df458f812f138a2bac1e4879b03da058461381d90e4e04c437c842526960ea20b0c1ed010e2cbc08b8107166e03c4561876d17ee0df458f812f138a2bac1e4816117fe2fcc505858f162e11f459186911802124c0d18a1883db021c08b8107166e03c4561876d165e0df458f812f138a2bac1e4816117fe2fcc9538b170c6211d42f28413039f129c85941618afe18c458d85cf0b162c5c1a6948711e6229a097c087165e2c7c0788ac306fa1db40838b370bf2182c3088b1b141603fc0b08aeb079204bc4c581cf17fe085491c81ec842b021c597837d132e23e20f6c58b162d073e0438b2f06fa058457581cf11fe255450a41cf810e2cbc07f8bf7020e2cdc2b28493164e526c38f828482c303fc0438bf7020e2cdc23c84770f5a49ec9b9915b0e1a1c7c37c8c0108560944425836525b223fc90e923916461e0c58b412f810e041c59b8b2f163e182c58d8611141603fc2fc80f115860df42c781cb162d03c60838087166e045c23c847703da2cbc3b08b1f025e272c0e783a124f61e5457589d7042a2c6c07885f90c22282c0b088a901fe074c45d898b11f6163c91c8b1681e3021c23b8479020e2cdc0e7927b15d6045c0f68b2f0ec22c7c09789d707421e5465f8bf717e609d45058c27088607640e3870d0e4e1c7c0e4898b015e1be460080f10712109412888b50c6249bc4af85cf060e1f1436d800a84eb11dc23c8107010e2cdc0e7927b022e07b45978761163e04bc4e584df099e061c0b081d31316163c2fa8630842b11dc23c8107010e2cdc0e7927b022e07b45978761163e04bc4e58475046a160c505816103a6262a0e7c087022e07b45978761163e04bc4e58107166e2fcc26f84cf0ea61e1c3c281cf162e17d45918a0b0baa11f45ff857f0c622c6c2fc80ff265504be0438b2f020e2cdc10a8b17025e2ffc2bf8b1b04ea1d4c3c281cf1646282c07f859913160e2440e81cb129617e4963827b0fe909d65978bff0afe2c6c5fb83a10f2a30e43598699164630146008633070e32bc982412f810e08540978b16842b11cc23b85e519e904be0438b2f17ee041c59b8bf308f211dc23e8b230d221e143538c01074249ec6028aeb070e0bac5d8895326ae08544c58301071e101c1ae8a6f042e5c04a0b948b153601c4183872726f204ba10acbf70d4e30141758087165e0e1c2398073293609e45058217184e1cf4bfb41ed810e2cac3578b13010e2fcc3518b2308fa2c5c2c68b1e822f021c0f68117163d07be3518b2317e6165458b847d0b3a2c4a0bdcb2b0d462c8c5f98215162e11f43578b12822f07fc0f6808702f6163458b876b0b022c6c0e88bf309be133c4e585f50baa081458b852908ea262c862854711ea165c42b8b130952045a0f6c209020e07b421b8baa83db07b40bd839708ca2e7c0f7840102f61a8c0838bf318f201ec357832083df07f40f7421588e611dc64841ef820e))) (q (ReplayFast.packedGroup 6 0xeec18e407b868a01ec0418a8d171a260c97c8a5c87130ddc0418341086e25cc03d80ab07122a344d58bdf177630bc23e894d16e64b341e88ae3044a536a1e8c34109be0e2ca8e878725d2082435f438986ee0d0421b897300f602ac60783db0ebe1e0424695030a0a0f4423e845f08ba2a0450a8389078a284a1e8cacb16ca29dc11283c513f90dde0558377010e4a0460783db072249143af878103f612345de838308420f442a38acb16ca2a842ae89d303aa157c53b83390dee1d14386871f16ce09446ca455f8616204c5b4455d84c631d453b454781560f441c1875f08fa11743c6894d259a0c9a1e8c7810aba11f456583d107a6151c53b455d88ba0f441e98a810a8f098c249450595e611f457e449393a611f44ef437786ee0e440434377892602ac591847d06ee2c5a249c49301550996132812c8927306460783db0efa068a1c8c77d181d0dde1ed808682d3337404340ab96822d3c0b48a3f06ee2d4c1c3808316ae124c5a287630f1a254c9ab83910a0a1bdc3a286bd0e3e2d6c4018b13080602aa282cb53147e2d1453a9849153e1c8c35e4391865a0ce454f928d14e90dde51f8479003e11dc013859b0d4616041c88083131e022c5a28b3d0ede2d5c1c280f70a521dd4607875d16b61e543d38aef085213745898377065a0ce454f8a75049a582491d437781062d5c23c84770eea1d743d38aef06ee1bdc6c890a314e90dde0418b5708f211dc3ba875d0f2a1a8c5a287450e1a1a5c1bb44dd899e007c1a0820908d2037c20284a9880602b20b4c1690d622d4a0b4c69b067e020c5ab8493168a05a4589820908d2302c6c8874482d31d8c0418b5704ce05a419f838310061e345ad894b129a4a0460792c7259a2a7c3c08251158e48745b4870d14ea1bdc3a24493899e1df43798407181e2d6c4018b1306820824116936129f611a2246cb6f16a611f45db445f931e11f44ce445d8efa1e0456b44278f021d72212c3d114d5108e3d096dc883f2cbc59196e11585104e211841d161d101e23c84730de619d21fac40d17110fc697789d287d711cc23b855887cf11cc23b85e3187d0f7e3bf83d887b71dfc60743d988e611dc2f58558879b4a0c91c439994061374567438fabbe3e921bfc70d0f4211e423b92810e3e1d745198a510efa094490e8a4c86c7002c819436188f211d412c434d88ee11d4084857486970e241c08b2e867b11cc23a915f094e4572043c08701062cca083c083020e2f9a19bcf7d0f863dda197c217193107662de81d886571ddc64343278ee60d32191c43711990c761bd834c85d713d4ab442d587124aba142c3d91b49098e206826284f70e2440e42798cd62ae20f3c1e718b5097612e863884eb18a4a61424b85ee092a117c5110d19020e3da8082842b129c5c041f58a22259a0f7c03d292d07b62de95b683d31b145d041d98eb64f3a08ec6db2f55045e25f848c80ab074402a41058a1216da078c4712ccd03560ae92ba810703c406a8b9f0682020c0788117023a03545cf8c470ff24ba41c5846907760dd41b48437301a3152041c0f1023a03546238b9f022e020a06ac0d50b3204140788117020e00cc00f81d903d226bc1a0846903da2a440f784310a0a0fac2358ae713e60e4c0e98a61047a4bc20f7c107022e03c40ec81e9135e04141a084690776061c26f8031161e052421388c913e60ff45738363135d07b623481872a2e0fa41fa89f311922c3a0f4c10501e2045c041811701e2041408e8341042a4ba41c587f903d2157455b41e981e2045c0828341042a4ba41c587f906ea1d84078811708d20eec06a81050d321a943c6985d03da252c4a68745258e4b3438681ef14a207a451941ef987a27b41a58ad883b30414078811703b207d41a08437197e500c3fc8469042a545c0b8882303dd07d606a8105023a03c408b810717c628b41a0843508d211ac1dd83930716298457386a513fa088c5df41d9820a03c408b810717e6007c0ec8a2d086a0d044108469038a072400581f52e5227cc314825a83eb03c408b846909c2137c26784772a2e0fac3d98a1d0e11076608280f1022e07641a0843728061fe441082152a2e5fcc0f7c033003e08f44fb89fb13fe107c50141d981e204140fa811706824ba4234838b00f6105a082c0d501e2045c0838bdb086e15fc0ec8b83045e0c1c0f78add0a0a500c58289e7197e16644d1838901ee232451194670c221c3408280af05ea0cec5598a55049a4e320f7c0d503de16644d141ef83b2041c5ed80f1022e10dc13a8467077607ba13ac1d9045e03c408b83950716117c4d18add142a2534966836107be51c45424235801603720ecc11d17a5035608e81d917a603c4083811d03b22f6c21b8117010e11e423a8761169e08bc183823508ce0eec13a8a55070e1e344a580d504f25d245594279866a2a1438e92a115ba1414582427581e20cec117423588f211d41ca8c1b13465054126824f156648ac5e1422f81e2041c5ed8437022e11a423583bb072a0e2c4d18add03df08bc50a41d9823a03c408b810717e607641c9833d0ff21a6c191846b17c62f3c55e843508620fc43b08251145a2c3c35383210f0e2b9c1be949b0469076608e80f1022e07640f7827914b20d043b092e908d20dd41ca838b077625ec13a8a3484f309e45a98387068201ec9748469042a) (q (ReplayFast.packedGroup 6 0x2140b487750156137c00f802709ae11d40e7808b181e188c1fa81a38aca15ec0d141cf810a06e63588b9e82d3021c053820901062e9a053c08501060ddc053808509c2137c23c84d7006211d43ba826302d20e5c5318405181e119ca9184692a060db40a4833b06821cdc34786bb03720d6c19541b989c2133c23c802d09ae2b240bf416982d202140dc84930d621a5c0dc8033014e098c00f8241015602143ba83e908f211dc35d875d0f4e08cc5de81cf08260b9c2c085e90c6217e41cf8b6514860d5c110830f065a0cf2119c3df014d06e6053826307d20214055801f004e1aac3518693011608cc66e8b9f0b1a1e4c5cf8581037108ce2058d91058906e626f84d7173e17a43188627027a17e43ee823302fe06e40df837304920ccc4c58b1b162e2b0c51d8a6f01ee1dcc10f807328310cce2098a5517062f0c4d183850665098e042840d098e098c37e86a30fba17a45cf44c7881a16342f58b89173d098e0e782630a090fd625384ad1e3905a60b4808487d302142cd8595039e0d863518b9e839f068c05540a787ea0214053877506c202ac26f8479003e11dc01380310eba1e9c0a381cf0f960b141f48493081e1ac419c8235011616542cd81a2858b322c19582b90589124e0428b9f07d7163428243e9810a1dd405584cf003e100c05683eb07d1073e04280a70eea303c1fa836109c211e426b8475039e0e5c2348a6306820ceca3884670e6e0cac1b69580839f0214055801f004e073c5cf859b0b1a141424986ab0115124e23a9614839f029c1fa80850eea0d840558033003e1ac43518243039e26c419c82ce839f11d40e743f5810a029c3ba8361015611e4019801f08ee11d43ae8d9107ea124c3d386b10de61bdc1218c5f02c2129c8b54493810a029c3ba80ab09c2137c267847908ee00b426b803108ea1d746c88ac90f4e051c4f384a720ca43140ab90b287eb00c426f877508f211dc3ae87a7028e00b427084d7099e2b246c8846918ca0ceca388c1315aa26ec4e189b72642271a053c085014e041c0438437072e233c1a08a3908cd0f9e27084cf09ae096c2638618814f0d8404280ab08f211dc0418107010e10dc1cb88cf08ce0cd41958417014e1de493d4361810a020c1b08377820e021c467834117ad0d86042836108f211dc119823519be1f74204801f099e02b401884df08f211dc3bd875d0f4e051c01989d904b61c2a119c4e1099e36449948233164a304c06f4361810a11e423b877b0eba02ac27084cf09ae0d841bb975907ce131c1fa87cb17d6166c2ca8b9f04b61a8c24943f5810a11e423b877b0eba138426b84cf07ce131c1b083f519a2096a1fac08313dd0f9e539808486ef02141bb8a73010a13842678d910e121a8c3834377810a29cc6c883fb010d0d862678ccf01090d160b69728858b002c267936101ba53ec162829507cd0216042834508f211cc01384d7020e1df41b08bfd173e08241bb833b17da0e4c22b8469086a364405f80dd052a19d21bbc34506c202145cf8bfd0412041c27084d708ea0ddc234832926065bfc57243778efa11e42398033003e100c1ff8d9117810d860428345020e1df405584e1099e11cc26b84750de6101c3538361136a1f741bb8ccb07ea131ca7d845d09ba096c069855d2d2212b493e44dd803e009c9b08dc72f0d0fd61fa83e7881656fa1b0c3610c5e135c0428345020e1df437984e1080e0f9c3db930305b20d842f4863d0156133c00f9361015a0a84253862908ea41dc041847509ba1bac86444dd88ea24cc4f4889d11ce5664254d6350a450f9e1a2810706c217a404286f30efa101c35383e70156133c23a83390e824f8463884a90aba228c31784a7095a3c8402a8eda8953007c0138301011511764f989eb1006272a1f3cca3020d0d861a28ccb06820d821bbc7dd29a60ffcadf4361868a332c083847908ee12a4a8384690406169a042c345010a0f9c6654085810a11741a284e109ae0ddc10484dd0d820d845f6873686ef021422e83770b7a0f7c10185d5803e2e7c1a080df01ba5cac23445bd86ee11743bf847308ee15642d3845d068a12a65cf84df08f211dc26b84750682541c23481f10c4615d41b5836f08c902161a283e719960f9c22e83770efe11e423b875d0f4e0d1426f84cf003e135c01885bd0afa0f7c0428203072a18740a386c11cc20d0448e8cb9095211a22dec3e706ee11743bf847908ee0d1426f8473003e009c26b8475011615642d3950703b60dbc21a86230ae90f9e1bb83e708b90c0e1bc83028acb2eac50b85ff16f5157e5df8b7f0bfe286a1bbc34506ee041a246c47d16b90dde1bb8505068a0c8424680ab10062ef40d1834104121d146c8846888bb0d140834377868a041c0558505068a0c8424684cf003e200c5de8341034608242348405080602b439e936086c31b041b086b6868b15941bb834508ba1b04043855f086e0cec22b45b7815217d22b2c345173d157e04383930d81157625384ad1e3d151e14d86c08a0b30c4055445f88f211dc213445d86ee0d1405583db18610fa612d849286ef0e441bb43898106082421b83352a2e0fa44b9882113de32fc58689ab11925fcc514437781062f5c1a2c3770682020c1c4839117be0d14571838b07a34ba41048ba6868b0d0421b897301060e444d58767142a2534966807b12b2) (ReplayFast.packedGroup 6 0x2ff2013c027039203f40408073094a1ed4019801f02fa2ff405386b30d4a090c0fd82a10dee0ce411a800b0c5e426c82e822d2c7a427a116ceb91fba066484741fb881e073a0fbcb7716de200c58b41cf8066007c12182c502c24212013c17d039203f40408073094a133c00f802709ae2ff40fb8339065a0cfc05695bf077210ec1d080bf0efa073a0fbc08102fa03f45fe81c900e6133c00f96ed03ee02b40fd8439076a3644267801f015a092403941fb82fa009c26b80bf076e03641dd808907423644adf877d1cb2299453741f78e721bdc0fb41c989be00c40a381c907ee4b520fbc7450d3253f20e4c0fd0102137c01881470f4e05f45fe84cf003e02b40a181f300e6129423c803308ee0e843be824503923644a8393610c620cfc0de81cf82c20c6c7a441c989be25e20bec775074103f626f803101fa540c0a340fd841205f407e8d91041205f4234834115ba2a148f5817d09c2133c00f80ad08f200b426b909515922a941e289c682fb100ca3840fd8412020403984a50f6a13842678479003e009c26b8475015a4d841a0833b065256fc39b81fb02c203f406480bf086a165c35c868f06e20da40e495230c520eec12d831e81fb4d8423a81ce810301cc25284cf0066007c01384d708ea1e8422f808101fa08cc922817d041208b40568cbf07224d84122833b0652058405f81cf86363e347988f5f1ee20624bf5417d8466491407e80810f42117c018817d07760b143ee92310bd22dd20bec2330f4203f422f81cf02fa32fc0fb417d839e08cc92284df00620fe40a4829f02f9073e04087a1039e117c3eb91a50efa211c181417d83fe17a40be429f846601cc2bf9245039e03f404087a108be12943da84cf003e009c01880ad029607fc2f486310fba501c260878f0b320a7c3be810d05ce1fcc18fc4750606484c28f88e112060c7c79294b724150c7e2ed85b320d50c0e5d98bd315ba19244fe42e7a4421fdc1a1839d2d650b161df8aeb084a2afa14fc4cf003e002cbc380dd02e602b2124c4c12f0d08ce0e78b9e83f711e42398498839f03f404087a108be01cc26f84cf0d661a94357928107420f6c0b0875f039e08cc3ee89590bde098c12481fa84c70d043ed424994920efc54b8b092e0229aa119c1cf01fa1e8422f80730d661abc1dd81fb94fa2b4c52492f91745073e07e92810f42117c03986b30d4a0584adf86af0fbe12943da84df08f211dc01384d7006249142bf80bf039e0eeca8381fb080a0fe40ff81490c6216642fc823316da11b4597423388ea149447088e711be194c4859241100e18244fe839883f71f7c65f852511ce242c405844703ef48cc20741cf89ae4a040139245017e03f43d0845f00e61acc35281612b7e1a6404084a5003e1f744ac85e91afa073c1a0831b18be3e220e7d5bf1cb25e1c9b08a2f14d22a045358071041204bc1df830281fb02043d0845f00e61294019801f039e1acc34c86a50d5e0ce412182cf0f42117c19c81f709be018415087df0f6a0eec1fb81fb248a2924569841f172603f411189fd178d07ee3da87df0f42117c1ed83bb25020e843af81fb0492007c3a2870d0066090c1198263053e0dfc52c92c708da4b9a14fc12f06f20c9c44f92cd258e253490e878d176d098e5618a35061a2a4a124cacb162e2d9407e8a42846742b4b1e908283f72b645808aaf14a22f1c5938a1f13c60df420e830d0ee107de206948883d707ac4e183c1157d07ae1e983bd138d073e04087a100e6073c3ba88470faa10342c88597305d073e03984c10102073c00580d90152020400580d9046a1e8422f84cf173e18b4317928f0faa1f741b683670efa0eeca7d829f17a62b740fb89fc839f0a8404087a100e612943da802709ae0cc418f8b9f074249145f480bf0636073c3ee82bf1e9258f47ac41cf8f42117c19a8b9f08f211dca8385e90c52279c4e290950e4a2caa040c07309c2137c2678479005a009c26b803101021d0c51c839115921c14161831f12b22e7c9228149017e2e7c26080d703fe3112040c07309c2133c0e786a101121ab435986b50e0a0f6c0408599173d02063d083a10ebe00b423c84e109ae133c5648d9108be07ac040836706ea1fdc9478b9f0e6a184465f862d0e72279c628878d12aa29144d18add0f12288a040c08105920a0c01884df01be03640fd8e8707e1020627084d7053e5fc404041fb83a2137c018821705063a1c4fa92ef136625d462589c2839f0e440e787a108be058437b81f797f62eca0f5c6f7081a313c5cf41cf8f42117c60e87df00e612943da8d9108ea42148449083089a13ec28f81b991ce068e485880a815711d475c908b211208547a440a7898201ce0fb8085014e02ac23a81b9034618b42cd858d03e616041fa80730d4607ec190855f0bfe1232039c475015602142c680a70c5a0fd427084d70a0a1a4c355873117b6268c52a87e500e63b2a0d1c0850eea0e843d381b904662e7c055847507ea073c05380850d621a8c34b81eb03e2068a0f5c1eb041616242b241eb83a207ac1a6899916f62be45cb8a49175601cc1c280f718ba10a412792c28467021405584d718ee15ec67f41b9810a007c013823301161ac435581b907d602120dcc085003e009c11981b9011508ce09480a683ef021466e8168839f021405381ff06c2029c0ff81e503ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168a106c05709f612ac23889390272568c47082670c7a0832173d5a32c8a5082162ca712b45072639e803b042e1b3c27d84ab2b52568c09c93e3296e18f411182670cee1e4c7b287010d7607242cb8df884c700f4131429f98d608fa131c4fb095656a409c95a328424f8c46f88e30ede18cc46b882b0c9e1b1cac5891b01ee0e14502424984ba1ae2119c4fb095656a4ad1942127c6237c471876f0c66093c46b882b0c9e489caea958b122a03dc1e6422da75255b20fdc7bd1506148a0fbc01f0d9e146404b84f11c7245020f5c01f009a5eb4277809505ea14640e584e883cf014c280803b111d073e3ab85cc839713bc02684bb26822d7c3d5930283931024a9b41998336142c0aa92e082fb1e0c547417b8a7e53720b4c7bd02d214fc0bd86e7098a132429189a10bad05ee49789e924c6239cba585d682d3528ca4a84a50c7a59c42924165a39e002c8174161894e12b47804151a2a24d748ac414da75e60120a3d37b22a904f69cf94ce826b007c9b9975f138904be44a82e8822b1a5c39d41078702183c95840ef89564952055c0ab029a22da055c9a521b1029e259947c806707f4019408781760432042c08322ba0aac8b44083856234ba013cc2516f9007e5f9801f004e021a040c4fb2b524e8424b407b89f652dc28f4073807a03ba030c8df2b5100c68cb9639238500b627f85012075009e0418027003e00b45ef8591003e05a2016c01f004e1e2c04280310d66164c52e89ab005a1a945dd8349129a4b3467b801f14ba2eec3b1838715c6088c1a7402d804e154c3c5801f09be00b426785f32a3a2b8c018847908ee311c93d807a80632e7c016c0270b1a162c0424027888e007c013843700c201cc0168081041200c422b846901062a341c58c1b07763162040c061173d00ce2008aa2805b01cc00f833b06520cd40198083005a2f7a039c01f004e020c0408073014e16740b440a788c60cd4546803306762974197832915762dcc26f84cf13560e1408a887d259a3254571877b07fa0e842fa8c6507ce27ba039c0732d6d0206041839707a10186013801f09be01841a0808301021a8c35781648103020c00f84e1099e02145ef86b30d4a1c243a28727005901ce104817b174d00ce27084cf06820cd43834031871211a2016ca5d16e62aec546832f0eca5c02013c107003f01cc0408027025e007c20282630059007e0188073003e009c0408ccb09821752018c0730d5e00b60138b9e803f009c267801f005a02b40538073005a00c42c3801f0066133c056802701560204013803100e616140f88cca8157534c105403180e6009c0408031026a1592018c027010201cc09a80ab004e137c04084d70c3a00cc039802d019a034406184a50f6a00c40a1813d099e007c05682a10186033423a8ef9007a051c90a9209209e5c8427c414788ea051c90790490332442a0a3c1d1292104f68f190fd1e0a47740cc902e8157009c01684cf003e02b4053c6f7173d00ce039802d019a133c00f80ad0542034406180270102129427084df09ae60bc2c885790c3a04d45cf8cad1996159434c86f708061d1439d82d908ea4e7478291d7288a40ba016c033004e60bc053802700e613842678479005a135c2c880ab173e0d0456497868157009c0408cca8067009c04080730066080c2ce8cca8067009c5cf8073014e009c0408135041600cc00f86b30d4a0d04bc380d90db61bdc60a82410e9a0584055413583e204be5cf86af1995009e01380730b2e04bc20489bd004e01cc2cb812f0102138426b836906ce0e2c5fe83390dee1a6400589310e8904be0398081004e04bc09e813513822ff209ac031003e270426780ad0f02137c23c803308ee165c352845d0d660544120835f07e6051ca83825b03e607ec0be880316122a2409a8bb682fb2c3c5488bbf026b04d4110905a827b009c09780730b32007c2c589c1099e02b40408033166e262c58b859706962ff42bf8b1b01ee04f435286b3048104f64e08b2f13961e0426f847908ee00c41af83f3028e072ca8385ff04b607cc505412f810201cc2f481ff0b2e009c3c083d909be135c2bf86310c4e079c0fb8bfd0bf2102c3ee859909821acc34c874318420374a9b80bb06ea04f48c78151025e05f42278b2f13162c6c3b293170222072a0bec4751db244bca48912c82a329840be8a58827b2a7409e815114c205f64018a3a82a30c3c1848a9a827b2cbc1878a58804f01cc04084df09ae009c0ff85e9014e165c2c5857f01fa18c4313813d02a20eec2028bfd03ee1acc34c86a502c2364411a832d02fa2b7c5848be3156e29645db8b87178e1dcc3ce87130a5231820bec9fd1586200c5734151827a05fc3ee81bd01ba1d0c84a8add150a0f1458240fd8bd21034627402780e6166404080fd004e165c22e402783d601cc2c580270f4e1e543a981c901fa020423a817d0b2e07dc11681fb03e6073c853907120be5fac0a88fe121521f1c00541cf86720cfc20795bf080e073a0f5c47300e6162c01387a70f2a072407e808108ea165c0fb822d03f607cc11981eb08aa41cc83b87cb081e186cbf58ffc84672cbc5618aeb13161d941be83c7260e0c72116c22d165e2b0c575898b0eca0f1c4549541063908b60f58b6d045a200c5738cbb135d08b656f8b090ee6040a0fdca251416200c516417d8b2e) (q (ReplayFast.packedGroup 6 0xf423b807b297e1b1c03c84810f1e14fc2ad82670442086c31e93df092e03842cb8a790029139607d90a087f7009c1fd80cf1f1e1d0c8758fbf0086129c0648f3d00ba0a6c27d84c10a4a125e47088df0ca6235c2408b31092d0fee0138f9f20de0b0c27a83fb0e7e3dd431e80c509ca031427a82c31b461cfc367809521be45cc789903f007612ac197945689d3145420784e089cb129c36784e500ba5f44ad488e111be194c93f84810a2a010c8c144e5894e3abc808803d2b56137623a95a887f70fec86f91aa87f741bc1bb83fb2b5111d601e84a709f6238446f88e30ca6235c41594bf09021b1cac5864b0db90fee84584dd1fd10dde07d91be84471a0cbbc41c9a30e45841b89010804f07241118026844b115429188e711d2283443881df030e25ac16c8e5f2b31088e8378223044a43ac7cd4225a1d64294112873d0d9e030402284f5012a43ac27d847107f60b2cb948f6510e6052c0b686610caa1f2423a809100ba138485f92f50b5a0dda270c51524ba0ff223ac4fb08e23fdc04985b31232148a1fdd0eb008a030411283fb09c242c21fdc4f5201a11d4b94816d07f5138622582a302ba1cf42348a5a89bf14fc9b64475a01a45a40ae850322ea115c1fdce7521c5088e06f90df2322437c8a790df2ac63bca013c1c9044643ac7cd802721d60dfea6791b0844b43ac8d54027a1d6237c8c8924121d6030401397c72039009e01390448447072406f90df044624e4a678f188447437c8c8914f11c620ac0778ef2839341bc23a81c9094e0dfc7c280432b5223844738653141a12047a6873d098211547148469044a0a8411142258c7a0894381422386320fec1118df4844b362c1ff82251be90dfe39e86cf0e1a129c27a837f0086030426f95a911c2237c48186532482235c240847f0c7a61047b282cb09c20174be88d5516fa17dcb32946c89c31ed404a84e108023fac7f1815d27dd138627085db0b5616cc1fe851527de3fe2270c15d3059137e06095a90e7a1b3c25388df1fd20174be8927f0a2a46ea26ec4a700ba5f4402184fb11c2237c329924111ae120423f94f328da192c995437fa10656a446f873d0d9e129c1bf800101823f74be8927f0a2a42321bfd5a911c2194c38684a7090211fc1bf84c689af49fc03041c988ea072406f44cf9d22124c7c741c9a0de13d426784d703923af226bc0430e7a13d4367870d094e135cad488e111c6240c329882b090211fc92b863d06fe3a847b2984108ba0b2c3da85ab15163afa26bd5a911c620ac92b8ec4899f422c75c8493807a11dead488e108ee237a23ac4750926010c7c2908321220dc4263c0c11fb9124e23a84a720de56a44708653090211fc2498f4b21260dc424cc0c11fbd124e7ad90af06fe12360608fee86ff56a446f88d72482129c02e97d11aaa2df42fb837f28d911d623a803d00863b7a23ac4751d7656a4471882b24ae424a23ac4752b52238446f84771d7111e6049939888ef129c329847f0a82150c29f84810c7a235c36d84fb08e20c8409c93e32fc21b1c133826b046619dc087855b05ce17e42d6830300f61aec2cb8b990d96132a181c631060511d6ad488e31056422c77b925721510c7e543811683ef07dc18f86550fa61c02193c6c1097e19aca6e877905361e4c2ca895b26222a1c15c835a81e31b1402e809109f611c4a39839927e6353447088df05ca03c492088d70b5e4e0c193849488e7563c2f6401f803e2722236c01f0df5119e00f8dd288bf007c2f0410b803e042a22ec01f24bd115e00f92dc8853007cbaf4425803e5c9220fc01f2679107600f92728827007ca65440f803e5042205c01f27d9101e00f93468807007c9854401803e2f321fec01f09d10fe671887f10f650fc646f94e087d7336cb5343e9897a491a1f3c34305e655fa1efc5c72d8e35121edc7d307a30f441ecc2a12eb90f46b3b88e12b510f3616394b0877f13c460943b5a79a4b5218fc01f0e7a13c492f84e5063d0e862539766873f1b3c25384fb2b52568c46f863d1fb649fa1ccd63f28e50dc62808370843b129c27d84712b52568c470821d00290e466ac838994be148a1c3c4a709f659221bfc11f05b64b6c90e437d904a237a1bcc7c129ee515a1bbcd4f10790dd60cd97ea86e350344a84369803e1b3c27a925f0e7a146404a975f03ee1394341984106c36024733435785660ac47bb434f8f7e546c49c434d867a14921a5c6492b450d2646b882b0d8e01dc25d8b0a86831d0cb96868303ed0cce048803b09f612ac23888e111be490446b8b7d27065624363813905c61c3c17280ff04e2132c8908332867b024401d805709f612ac23888e111be238c92088d710562df49c195890d8e01e4128842b01fe09c445788b510ca249c33e8635099650cc2d981a0865f007c02b84ab11be238c93f832f1056136428a872b0f4201e4133833c867f0b0c9dc433da4ea0d0a199c8af0b665ec2197c0572482235ca2f96292b110cb69f18251095604e4a4983851605070e0e1874886570af4bb295cf0e860a3c17a93d6864f03fc0d0886511f61582124d50b00960b0c830828f2eca5324332824114e60922190c4fb0956568ca1095a927c604e4319876f11c6093c41593c7070a562a14fd2b909ea0b0c609828f2b9e1994369829e863f0b349e6431d820a22c2181c5a10d5e) (ReplayFast.packedGroup 6 0x1f34bee45a18c5215e42348043094e18a427995a911c2194c23f853f26b61f342c985172032115471384c11d4d164e2dd84f3012a0ff40ecc1d9251511b623685f90b2616842f2c0fb0bc3437c80e45a1a1be46c2236c057095601c42d085e10b7613cc04a8b3b0aa24d6c236851701b9178685285bda8f65ed22d0c5f90b27173c26e45878fa60b2c4a48179006e5a6224ac057095613ec01e95a90102238446f865311ae52fc24084950ede23c22bcc4f30fa605e405c453b8f7a0884b4f42f78c7a14ea070c05f019206f417b896a804f009c0708f4a85ef5f6417b8289aafe04b4144856f01d204320b4c27b1019038683780e12136427c2de85e10af2164c2c3816d13ca0a840b4458789de214425f85e50c7a033c2778083231e58dc2d085872156466c36184008bcb18f402e84fb2f8e148c15397cf11c225c437286c309de4284200909c8b27164c06790e9054e05a22bcc5e500ba5f1cbe785788bc3126407045bda13e41bc84d80e10b7a17842f28477019e46422f2c0cf2105178602e906f008a13ecbe386730a465f3c46f924127062df40c382d9210211dc2f091ad233a05b4a098d4523620eac011802f01d20a244cf957e8bc341bc02e973921d916f62de85e1070e17941c3901c8bcb03248c845e18baa5d647ee45d5a01a03248ae45bd8b7a5d1484b45bda00e5d648a745b19fe25d648714593afde576c2c945afafc6434a2c9d77d26d6587a23bc4fb0a46237c92094f316fa235c02e97cf012211c4253832f00860204ae4946d0c86094491c925111fa16c496c84772759158606090428a1746bcbac902489cb4054bac917689bf0624a8a4111afa246ea070d06f01c2044427280af0ac23b7c77d8ef30b26166c26f94cf11c225c42858ef089bf02bc2cd906f1de2057426f45a18f86013427794a3091614fc31e86e928d1137e02e8efd012a12ecbf194a309be3be22cdcd7f01b9164e02e97391da1161eb5e936b15e9158625589392762238448189710ac2423c84385872f8e1b1487090831afe45343e194690cf61b8a2c3c56100ba12acbe88579812a4244bf1908c8ac324e446f924116fa235cac48251095613ec36388e31056238448193ab031a064402e97d100765124968827103a64c92272d06f022203842728eba8a170ac4b2c44e588e212ac49c88e11206139484090970ac215e407d83991fb212ec6bf94a30a163f8a2bcc095018a3fbcbf184bb1fd6528c29f8d8c8ac3558c849450b8a7e51a2272d08f2ac642b40628fec822341bc08891531dee433c0e4c93909560174be8803b012213ec46f88e32482235c4158b7d29e65344ac486c72892094413888b5124e24042b0874f0a5e50f433e411392a20b8444b4111a11604440628fe882233bdcb8780ef2151038627d906f094e56a447088df0ca6490446b80e100ba5f446aa8b7d29e617dca36819104a2140c75c95751d91038683781c92b52238432980e10a1655d42bc8efb0e821c3483795a911c2194c253804308fe1504197864b11c620ac46f88d711ce242c02b97e12b1201e4a5b8113022209a44f6878b09c915e6ad488e10ca655d42b2d0250abf03ec8e2450bab52238c41588df11ae238432983070a161c3476f855d894e015c01e97e12b1201e458a84808a173f7407d91588a0b0174a3988df27e6490419693828393454cad488e10ca655d48de40e1894e13ec07095a911c2237c329924111ae072427c805d2fa235545be94f30bee51b40c882511d72140e01e97e1297e4c0408f44f980163f720e4d5a911be235c92088e10ca6002c25384fb08e20cbc02195750c8611fc0e4809100ba5f445be94f30bee51b491c825124a223f42d892d9099611de366867c83933accab1903081c3129c0e4870d01c20fee00584a71dd245845a390108393002c0e484a701c3038402e97d12b52238423a86532aea3c92070c00b20a25d148164027804e03841fd8476892f145426086cf0e860a6c067938316fa061c16c93910e6a0d0c3f98689092e04b4267c01b2729125e6a283df030911de87580cf1f350feead484a709f61d0c14d80c9019e13041fd8043092e017479543fb819e3e12070c02707f6038423b8e8f0e8612ac02b893911be238c46b882b2b123d2433b803b00f2099cb868f9a88ef0fecad4802701c2133c27c8e8f094e1d0c27d807b08ee1a74b9680d689f341bcad488e10ca6129c021847f065e190c46f88d7248213ec23884f91d3e03ec746809100ba5f445be94f30bee51b4928870f0b62132a27cd06f2b52238432984a7008611fc2a0832f0c96238c41588df11ae239c485874300ae01ecac4958b00f21e2c089811104d213e407d80d689f34874272c92718c222d43dc87e30892202223bc8e31056015c01e924f092d038683780e108ed0cbe25395a90086567a070c2c30e7e031486f80e11d8213d439f82c327e2031436780951272421c01d832f1fc911de161906f0e86437c27280e11de613d427d84710956015c49c88e111be238c92088d710561b1c843803b2fc201e4089811104d240740488d552fa253440e988b51a9e24042d7856081c313d427d8471094e56a447088df0ca6490446b80e11d72010c240847f0c7a190c38286c31d42024402e97d129e651b426585b124a10386ad488e31056237c46b88e10ca6129c27d847100ae))) (q (ReplayFast.packedGroup 6 0x134ca098d450e76130421e8023005e09942674191aace0644281c4fb0a450646386821709f6238446f86532482235cb5e8b7d29e64e0c0c8855d05b63aec25586c70a06425a307d06f0c1e033cab380c5042e1c34183901d1d4e1584ad4460faace17bc36d85f5a12e002c7ef455d91c620ac46f88d711c2194c777855d232117bea64909e8bd7171436b83fc8607002c8d7429f804e0c0c14f8f4b2ace3f7c85090972f8e072475d80cf212513763de880a853f009c181829f1f46009c181829f0cca3cac06b82951f4a17ac15e874309b917aebe38f9689bb54d4249c12104261a3c46a4377afa2434a14fd09f053e033c8508fdf2f8e424a1a0d0a906e23fa214fc29f01b90c0e01383771e9641bc18195670db60d0424985ef09b9124e30786db001617d21a0c6db068217bc84b43419272238c41588df11ae238432986db042e46c41a0800a8607559c2f584930606030475d4303860617bc8d74303895613ec49c88df11ae1b1c2ad88e11206085c23882c9257219940a5860d1a724fbc29f87b529620bac3618d4d00065f8408783028c1b08cc85f4493892603047654493818a124c3064611807a12ac27d8139049e0b9a249c2170926430a306c00b240d17aeab385eb0db641bc30685ef2355183610b92010182002cad48f27060e158647088df0ac2238a2f5c5eb01823bda2f5d567042e12548d545618ca6235c415855c86ef009c7a585610bd613bc1bb860d01f6183e0648efc8c1b1b6c00584dc8beb030478c43778bd613bc2b086db042e13ec83783771272238446f88e30ca6235c41585f50ce6183400590a48beb13bc10b85f51272238c41588df11ae238432983070c1b03ec2ae90c28beb12ac27d893911be235c363855b09de134436d851708e2002c85890c32c36418c0de816d0c4e4dcca09437789de0ddc36d800b235517ae2b0906f2ace03142f586db2f5e13ec23890c3214a586c33990632efe42c22f5c6db2f5e46aa2b0c5610bc3559c84b4587842e08ca2b0c0c10bf2085c1198eba8a8f061c3ef860689f313ac2a884bb286e007c24486571b52006c46141f789e21b3c39e81f686830c1c2ae41f7868207da19cc3391b11009e0138f4a83b316ec27883fd031b13c42f381d8804f009c03d818c81030da419f90eb01b901ee837808100f65b1226ec0c11d81131eb82901c80f70e1c253807b00ba5f448aa84a70b761454314942711be149203dc387094e1c3403d91552ada238446f88e30ca6235c41584c7060e157475c80c9200d01ee36d84f3012a102c36a86d71412585c9ad84c70e821f5c3be877500f61374260854689bb1b6cbd78ea480f71d04253807a898f1b6c27c4081a0de131cb62870d09ba020402e84a72fa246242dd85150c52509c03044dd8e1a020404a842900ba129cbe8908c898f137426385871e2e19342b04587a6c60da47f244c789ba131c2f580c50bc1131e26384dd0bd6015c255936306d216f481444dda0de131c25384dd0b0e010c2fa90252eb23bea2fac4f3012a10a416180c5019e3d94b648eb08b0f161c2c9c00b1fd9161e39e84a72b522384329858708d217942c984c11c51137638685cf0b41131e9b184c709ba0da480644c78bea131c77583691d4908ce01e82330271164e11a855f86d20372282c2a11b0e020a0e4c371094e498401e8504831b157c013859326c641bc307818d0c1a072477980cf23220a9c170895110862834acc460f831a183430793630919183eab1860f01f64d8c7f2460fa6c64292306d363210d164e2af84a72e2e0e1c848455f8062427a26ed36322ed00c6013855f09ba00c430485928c174ebcbbe4609819e5c422c9d363031a02bc6128b7d08db4904b9a418da6c646c2018d06f08da017425397d100620cbc31e80cf05861d0cb6087030f9a164c77c4031a0de11b40c68371094e0174be884fb2fd6300c0c4853f006243a40b7934e831b11b4040c4a700ba5f4402197eb2b5202040c688e111be194c92088d708fe12045be946d0c86094491c92db0cf911b69b1914f08da033c75c446d894e0174be8860906e2458c770862908da130423485e51c4d18262538eed22ce462c260862908da58c226ec55f20de182426e90df212d1376255805d0b9e5f4426e4609a6c6421c2fac5cf092917be07d800a8abf05a42af85eba6c646ba2afc169204a157c00545e588aa113c8c7446d894e33b42c34169a10205a423685e5018a4d8c822446d819e173c23685eb01f63a822f5c0cf1df911b62d080fb1fbd05a6837816908da437c246cef308eb030480e446d894e41bc23681692b522384329858708d211d402184a72b522384329847f0a7e23a443888e71216123477785b781824062246c455091a13042798e270182408c80d87e50546202c7158d810f6a27342db448d88aa13cc77c8ef10fca4fdc4058ed10f6a584223ac48d1d9505a6255805702d216f486f919082d312ac2e785a12b5205a447086530b0d05a601d84ab09f65f84ad488e111ce237c47184750ca6242c46b882b2b5652fc36380ef0c96521c8c7897f089e1f944a681688b4300ec02b84ab09f60204ad488e111be238c23a865311ae20acad594bf0d8e01e432595fa88db41bc23685a1019e13cc2f385930a2e3a9a2d0c4f30bce18a42bc84690b42164c28b82ff26c630946118dbe8bcf) (q (ReplayFast.packedGroup 6 0x5b40668399013612440b680f101ca5c52078c0e501863f7c02e81d1212658e484b82c51d7503960728a7f094a03c209cc7f30e6d04c62d694f729c1039604d849102da033407284ab1d7503c6ab380e581ca026c248816d019a030c75380c301a2401cab1901881cb026c248816d01a20392077c0d31de5039607781d1026204e41fd80e501e215848f040f189ae03c2072c0e50e1a07441a6832d22b90fee09c813101de024c0b389e505420fec24a91e121ba559224ac1d101e212540e8834c81e303c48b343fb827204c438683fb03ce45821fdc70d03a20d348a54139826203bc0e883fb2ac6454c049816713ca0a8402684ef027224e21fdc05d2c7224e4ab180710db60fec1628674826304c42a7c0cd1ddd039607291cc89af0e1c8c84131826203340778ef70126059c4f282a1009a13bc27d85210273183c470413181de4204ba280cd1de503be2a7813909ae03bc86f919881df0744049813121be0174b1c918d243203bc19e88272ada490446b86808a9f135c09c90df237a1c340e886692ada02542d744d78272427c03886a48273135c066813889af02bc0668ec50d1a3b2221ecb5113a219ac2a7848e83d3030c3544093a0ba024c0f4855c8127024c849437583a21aa2181c0c3200d086600a8219043655920f4c43d03d1099665e903083d3024c83780d12125024e04984fb04ca148446f924103d2417436d906f060e5df42fa426584ca024e9b1809284cb024c2f084d709e609941ba84d70bc20994183830286eb0dd47f64265812601c40f483070abe099226bc5e109ae43cc04981e90c3603047f994c921ea0174b1c461ba992092226bc09309ae1784338864d08f63c5a2f0c1e90d51135e04981e90d520c1c26b830301820da412444d783d2135c354902503d20c1c06e80932a161244164804b012a0a54a648665098208fcc189249150e29cc999982a89bb126475d44d783d241bc21ec4fb247e5df21bad09f087a0b2454a41e981264d8c04981d10b9e07a4355909683d307a436d8093019a186c77941e981264d8c049817503d24ae484f41e98186033427d81e927760dd20f4d09f087a024c06680950852017484b8ebb210207a441d92568127426c049839981361244068816c832f05ccb944093832e024c2f04197813612440cb816c86eb3f740778ea0832f03340cb837506fb030c7f043759d76558c8404197832e41bcbf7905c86830df4ab64197819a065a106d0eb214907a682e90fb2139065e0e8805d012611c40f48ebb032e0e649f982e120bd065e0e8805d09f611c410695631272416c47088e711be4fcc9f184791216490416f82db0c6a1b249c1946b0cfa065c49392d9116a25a422887ed09b9083604a90a5210642bc19e956d2fc642aa0f4c09303d2427c27d820d0a42237c9208ba50666420a106d0df0cf507a67608139a1be3b22049c09b092205b4049909a81cb0e1c8b04093a0ba0d0426b804b03a213ec23880930d2e00f41ba82bb2b524f8c09c820d2b46238412780e503d211e21bac47107320b1436d800b1fc20dd431c90aa8d2f033475d4681a7062df42fb946d0856094407f81a127b2219226bc38721010d0606884d70d02433c061834129924342340c4d7042e074413184d70d0203347644681a572052c0b980c3019a3ad42d98ea106f23afa26bc0d109ae0744340869721591a0603886a289af5a5c8498b4b0d5a3f7c0e880cd06e21a047938f250d9e145439e84d68d5b1ab40668ea08d5b42741ba905c8d5700f402b84fb127204e4a1095a311be238c139876f11ae20ac363880f28c51aa604d80268c3711ec183861b1da201741b88efd2b52237c92088d7270643eca3681871df2156c58c46a5a12e1a8e04d849102da1b6c0e88ebb0d2e424a346c68d1fca1b6c0e88ea120321a5e01e813904de098a346c1d10d02453c779919119ca19ea340cebb212642041b8833d2b5119eea2b8675867a453a334c33d22ad19868188eb301de405232ac5eb0fb1193e754800b1dfd18e62fc94908c47464400590188c373a9c0058ef2858b13ec29088df11ae1b1c9f188e3105600f4ac5813901ee09cc16243fb87f645ca307c97117aa2f2442945eb8a2a17aa306c5150c4d182e0698efa8bdf40a493090088b0f4984808432d807a015c25593f3065a5faa2b0c4ab28e6237c9208ba50392473224ac33328e50eae01e93e3027209bc3084249a6c6012c2e7906f07560aec0629509049212542ae9097094e158477e94730c1641722b0c1c9214115760628fde892b41bc24a8efb2182017425397d10b0d125610b8eb3092a410a124c74304910eae1d580af01b910f684b837121410eae13285f4864f1d142348e2885a7002c84b426581ba025483781d904ca56a4b898524853f090411f9831042629cc34786bd094a1492132d50b0592179495c814b0096542436d88e910e20a7c10b8264853f077c0c5905c85130c246df42658c1a3be20ecc51703b106463a08326822f43ac169811682db009c14f8f4b02da033cab3816d060e41bc10b90970e1a56a42b08eba82db426c83785ef0c1e064484982952f720174b9c804b09f619cc29197cf11be490446b8b7d27060b640c38265094e43b48d6919d0b8e05b40a281430756008c017899f0511099602e97cf0bee19dc14a909520ba4274bbf816d0a2a) (ReplayFast.packedGroup 6 0x221c367955309da171400e855504461382070c0ab09f6038429141fb8d9e1cf4aa984ed0cc65d1c04b8519080503963f592aa81c3238441880a105424ee484740ab80723ae2049c00d09f6024c0fd829f068e03948b0902d23ba00fc02480e10156570a072c4fb03f60d1c072906e868f031c1a39008853f07ec14f80c720de465427d80e582b60394841429fa0121fac9f441fb89f607ec8b08f03007e0acc1fd41fba1064fa4159883111c207ec777409389f6024c14f82ad09f6125483784d7aafa422a24ac2ad097613ec063817b2021024e24684750125123676f847589f612ac01c803080f7044c03d82108807103c2458e31003a088a03dc027001a047cab1807b06fb031c799420daf9e41ba089c113041a193484b434d8fa60b32106c113041a0df41a68eff0956457438681e6869b555ca1b84bb0c7a199c32b90ad09d6154424480370036420c9f482b3106e20bc4f4924108ea0d3483792e32e7e3b4c78292f308050d362a884eb0c5e0d3223ac05d09f65af487d906f2ab23b4c1fdc4ab13190df61be81351de50df627585512aae12ec244803706ea423c6948ec886eb13ec437434da7ba1baa106c00d1f2e00347479563023f00347a44113841a047c08991ab21d60d348ef916105660b3a1a6d0eb237a454c27d829f807e21ba106c29f023e044c1a6915d069e08348e8434f89f60d1a1a6d0eb215a13ec8418347a84a4fa2196c15f2db10c9e8759198853f044c08f829f06130b4c8a7429f853e0b14169c2a5059f00fc6ba42c5a1d6423a14fc4bf09f60926156817a823f047c108c00d1f2d047e0068f9f0226047c0068f9b21d63e8a08fc113023e129400684fb1f361b6c108817b8a46238472488530c7a05ea0f4c4d10b862cfc428411f8226003401384fb0a42238448188e71216237c920938311ae51b47c282a701fe21d44b8805d27e60b7c16d81290982214c7248bc502da047c29486410d9223e448082a7122e22d41a3864704da001a0b6c7bd0ab636342ff853f100e1e2c2d2416989da198cba39277090d04d601c84ab09f602c449c898d11be0c24a214113801a02bc06c40f19c62398a072c03f2b85024e762803f1cd901ee0068e9280630ab44c6400d81ca0034018804b0576542404984ab094e1822018c00d01a21aa2006c00d00f600c42539190801b00c4253807b01e211d408980e50062124404d80f1019a009c837807b026a129c057816d029605bc61281692482237c066906f2a16011414a800d234a0b24332829e801b112c00690ec82db4ae48d74113806203c403d84a708ea00c4253813500f6039407880cd20de026c013950b2362044c8ce407b80f600c209ac0f10182039401880f1019a1934253901d20de129c27d8135291e05a6bbe90ec826b0174be784a701ca05bc2e084f3026a4f2c2f9877f0a96100c8d641358c5246b2078c031094e12ac779807b894a553c0724031806201ec2db80e5012605bc04d80f125720d3c09a40f180f600c40b4864f04ca03940b6950b231e024c0b7804b1afa0a84078832c82db03c403d803106ea41bc06185ef206505a60b680c302d203c412480e482d307a40b640f1859e03c209ac03100f63f82078c07b0062039404985c109e603c422e8fe081e304d403d80f1046a4642078c03106fa01ee01880e5012605bc03d80f1019a0b1495c8168858b039407880cd00f61aa4a85906f08aa130419340f1869a0394049816f01e24ae416282d301b90b161a6803103a2030c1624197832e07cc32840f181360d3c078434d81ca0fec1a680c3018201ec12443fb81360d341a7c0c3004d0d36072864d02d901ee03d82cf80e200c426e407b81ca024c0b7807b009635f415084f32572542c09a80310b820254167851900160ff4361848d21620d3c86042cf826a00c406e81d1058b03942e78fe50d563a8203dc0e5058a033403d42c581ca03c4061807a81e300c40784135826a559c03d80e4826b03941a6809281e33a84ab18fdc80630b3c072809302de03c495c86db013600c4072809301e20b141fd90ab02de170427980950c5623b4be295af03561f1c0a28135280a18842be820a87f70b3c05780e5012617042798095092217e428d83fd0d86149402e809109f611c447088df2482235c059964d28d90e660178222858b0394049816f01e24ae436d809b059e0b140668030858b0b1416780f101ca024c0b792b90db60e641b883ab1df90e668d8914f19ca3bca167c0f100ba13ec072809302de4ae404d80270b8213cc22b852511be490446b80b3016a17dc0c382d90cee050c0a28029138a1ccc37b8976858b0394049816f01e2170495c809b169a009a078c0f107324662078c0f101ca0b3ca858399231e024c0b782c5008a35f415084f3012a0fec20586c309f6148447089712c4d0fee16280cd20de0174be891970733039416280cd20de0174be8809302de0b3ca8585c109f658e429088df2482235c059946d030e156c0a289590732470c31486208733183484e434d82de2d52196d633069d0b1605782cf01ba074410b82c5212e0d341968ebc869b03942e786ab1d750b3e072809302de170427d805d0a42237c92080b3030e050c00d8d7d028a026c01384f30c5e17cc1fb82ce858b02bc0b6c0e5012605bc2e08b4d01b903c602e90932c724282072c09b0922)))) (q (q (ReplayFast.packedGroup 6 0x27cb8e804102320c8406a4119802a027c253831b02325834be585a101a904668378015013e129c065831a81ab005404f84a72ece3aea04fc09f210102c61628eb8813f005406a80b1013e13ec08f84ab2d6a046415980f905423c548de411f81aa005404f803f09f6047c15082b3026641bcb9d82b31dee43ac8de41339e2a182a096c1231cc5047e16780b0820b16b40b440d58162027c27d80d509565ad48d580f98a3a0ccc19e40d5802a02c402e809f007e13ec8d5810501aa0a8407c8ef301a641bc0ad93bd25c64b8441790ed0326490424b91ac81f346c477980d320de03be0ad813c81ab3bcc01f80a1105e49045be82d901f203bc83792e32d7a20c447084fb0a3e12940ad9383030e20d493182ed106e242c3a1829b0d9e43b48d6851527221cd43ef87f30d120354096919d099e0b041ef8342820b0d3c8d740b1802a02c427d81050956047c255803f09f62634159909e823f1d0c08f8a6d05423c5208fc057105e20cc46b882b2972293c33b9750820b027c0998015020a047c10742118a2e0a1c14c81c2841f5c6400a4133802a027c0829021023f00fc27d973a820b5a5c83740b1813e005427d80b103a2041426384ab2ee640fc07d92012e5a19dca5c88d927e90356b6587c1089e035440481e301ea184a082c03f09f6131c255977323fe0acc4c640b1802a41bc065901c813f027c00a80b1055e0acc837800d020a5ad484b95570c9a3bea082c1052c3a31cc0fb901c820b0414aab8564820b04143a1901d01f65dc4aec91ec820b481c07d904281f300fc050883111c20dfa058c03f014220c44708502813f027caab80b1013e00543a18119054213c431796f902ee1962058c09f2aae041400a409f802a027c07c8119007e0acc06980b11df503e600a809f01f1046601f9672813f12ac08284eb007e18bca1b85510cce195c51b8b4d0bda052c0bb809f106e27a408c82b32d9904663da863d01a61bac77d4105895603ba07cc03f001a13ec639898c8163015c31784fb286e199c32b8a37169a052c58e882f069220ca00ac119042204648418015023203e4bae95ad044202c477740f9823e046400a800d041e5a2c157918f053e03e4837847704a503e600a820f03a2141cb45805d0082023c25384fb08e256b4ad48c03043a190c32588df0a5a490446b8b7d270617dc12880f9085604cc4248815124e1d44431921d020a068214fc4a707b5083e08f8119002a083c837829f2c1a129c00684fb04a6264214fc4a709f60f443e9918f055e2642107c119018e3f8208fc015094e206408c847b001a099472c968a8233083c08c811e841f0464107800d002a0c9c253892d07563a4a136cd5905b2544c3ef9390841f0054197826d05420b7c10795a911be235c92088e7121613ec25380432842192c32183270232009c00680c71e662df49c185f728da0b6c18585290cfa247c492891711fe0a7c7e887b93052202a14fc73d073d09b600a95a911be235c92088e7141a129c1978643064e09b408c829e85bf0054253892d023200347ac420f802a0cbc31e83270232003410782a105be13c47b28fa485bf003472c420f802a56a446f88d72482239c50684a7065e190c193820f04db2df49c185f728da0b6c16f867d01fe249c45a826d08a20c62107c015064e046401380c7065e18f4253800d125a083c2788f430d9e1cf47b2834d0e010a7e14f8026864f003408c95631d26005408c802706e20a7e006837c844b0034799420f80163d0209ac4a709f656a446f924111ae2df42fb82db05cd046627d8015094e01044c682a5210103dea1995c4802b005484940ab8f6a240c2eb4093aaae466203dcc2501690056049801509f636da00ad14f012601ec8ac8225002a555c847401589f6005483780f7015643ac8c2966b2af902ae055973b1dd103de2e9893e802b04d406380ab1d72074427d84710956015c290893f01624f8c47088df11c609ac139867911ae20aca46807701ee023c08c884d109e083c00a8531102a05548454135826a3ae487597c7202904d609a8fdc844b11d4112864d1d71089627d822520de0ab426b4225844a031c2464225844a0ab41f59010844b0ab427d82e103f75d3c29141138f865d0451e40e18c9a3a7a049c093023e558c013800d1159024e03d800d1e660174049846d24b5024e0068fa480f7024c03d811301c207ec006902903ee188a0fdc00d09f640746db81f722ee5bdc43740e181264644089807b0126038427d81fb235613ec00680c720de056c112914e83f736dc80640e1a322453c6948ef2812701ec08980932aae0384856864d001a037c25d84eb0aa2122401b94370cae199c31e95570c5e28dc07185ed029605dc3da809f1f7258ea070c4bb09d6154424480370c9a00341ba80df097613ac2a88489006e0064a1b86570cce1934aab862f146e038c2f6814b02ee027c419882b0cc2146420787d6812701ec089809301c207ec193829e83f712ec81681fb23bd0a7e25d8347053e1b3c39e955309da198cba385550916006400e822309d240bc28c840f1c610a7e1a3829f007e003427d8f07095639644c6429f89764594804829f22c50d1e25d85ad210600fc85686cf0e7a4ee40b482a126862422070c11300f6038427d80931b6e0b12070c11300f6024c27d8db701c10a7e04b97e91b3a) (q (ReplayFast.packedGroup 6 0xd9626684d925aa1c02111c73d0d9e05ac2e0822307324b52180c703279a4e8a111c4f102d617041b287008117130404542158602256a0e7c1cf02910696367873f2e8e198c25d8223073e06940d49221304e0854b8642238d9e5d1c33184ed2aa612ec0c2848b0036007496a82230b9638c20dec73f05ea06f428a85c727222564aa6439f8cc613b4aa984bb0916006c00e822306ff1dfc71887a72d1d0df62f58a1d1ec90dd6165951886e3064c45543658f9a1f1c44192d4869f48bc0fb431d977220a2167c1b507c90a7e02f8295008e092cabf42638f6a5cc42ee42498e5a4d443c986b6846717ac27042158d1259e20e7c959272106de0db81bb02422ba414895ba813b1e8404e86150392108c5f285a283931034a2741a1af461cd208ec40f039e1f6202ec09926e20ff202bc40f0fb1009e0118140802b0ad48d0400d823a426c11984ab09f6015c27d8027046612ac02e8015001a5d5c84f405d88ea4f04837909301963f7a02bc05d00ad04be1638f64823b0054b2d800c80bb12ac4c440578a42009c53684ab002a085c27d8940801b425c006805700ba0724097405d80ae0034013971d023a11d480c4057842a00342e78056801b06841248027015e5cf402e84a7001a098c097c0270082129c00a821709f656a4a1095ad11be1dbc92088d716fa4e0c2fb842b04a2489c90e8031025d098eb1c8eee8493009c253800d09f6098cb698041063a0922131c4a7042a00340138263059e0c6c77e80cb01f5098e10a800d1d7a009c14f800d2eba0aa47784215842a08cc84b84ab09f6009ca5d89908467003475d4215842a46ac10a8fe5004e08cc13184ab09f60d369e0834884c7068410ac23304c608542538027085a015a131c263042b129c1198027085a08541a6800d1d410d3601382332c1a0d26065906e842b0854013431d8062193a124c00b1d6508ce0068027046609247608475214909261a48233a12e0924131805780ae009c02084a7011e005410b84fb08e21484a1095ad27c6237c3b786110c66235c119831d2919098e0068ef68493005410b80272c1a00341318eba83433b04006c015034200341248cd301a60d3a006c015001a13ec1248cd3097e19aca6e853f2dd2426a124c1a1004e0034b8e9096834300541a684bf19a609240d08027215205540af815b20be463c8378351852a04a403184cf2b0909261a684fb002a009c0068cd3213612fc124434f9112009a0d0d093001a009c27d82ad2e15044e15680a3106a498c41b89e90342044a1a6d09709f6129c0068027008200c484943498db6009c27d84a70082002c0188fe0868f04a43178063064f05dc22d820a863f19ac18f41918a9a1222006d09f09220054006870d064e43ac0c890972126009c14f8041094e13ec4c682a92129064600a83e90322426c00a8665004e056c8379097002a0a5401380c71fbe5a2c1508a872f750c9e15e828d008e19943a184930481064600a83e9212e5fb4013400d801a0c9c86b8347001a0054146866b097e06421a3c00d004e0324193973d235d0c9e00a83e9064d0cce0ac90b8864f0ccc193433d82b64342199c0151eda009c06983a12d7d0c9e19380c9004e3fbc28390c2864f005409ac73f057a0a3402386652eca573c0908a8713820f9a08bc66b052a216408b400d801a427c1f4801480c3056c0ac91f4801b04d48d78135001a0182173c0af03a2036a006c015001a430c917828701b504d61738327026a42b2031c295008e1304094895b2882018c2308351141d0c9e28582e780c2129c013801509f60b9c8cd866509e23d94150899085cf009c14f82e7065e5d72173c027002a199427883d91ec90186030909681170a5439e982313a2199402382c715b60f345439249279a0d543e4808b0eba16242ca853c80c3009c02084a7002a085c27d832700c2490446b8b7d0bee0944173432f8552469a193c327065e41ba09ac0270082005410b8134865f031c7ef4327804e583484d43218fa6376a17bc4f12b2d0ba616396c285bf491c2c59058859f005436783be858b07fc7084287825213c433282951eca1cf42609823058e08965399310843311e4796420f8c5a1fbc7ae41a185ee2cb209bc2a107d5047e00d946e8203031c79c40ff9e7a193479c40e19fa203847e240f989da100206ac2e90202068204fc4432fb101de9559190802b003400a809f1f09009e0068f4a8033198c27684bb0916007400c95530aaa1b3c11184e92e8d005610c811f002a035404885f90076015c25584fb08e25c3c03b807904e209a449c93e311c2237c92088d716fa4e0c36382e50e1e03d4265852f272d005608f80d50956027c01381d1001a13ec07f801501f23f3a00ac0d5002a083c09b421d8b824b542f1801b091d03fe07f8219823e035400a8137860e12ac0f340ff823e027c0138015001a03fc7d080af09221c3428d84f10e861c3431787e5173639ec3fa97ff0b7e0ff207fc11f0122035401d80570956027c01381d1001a13ec238821d1fa65864a3993f310d2238446f82e505c609c492088d727061b1c07f836510ce068409b8218843b047c06a820f812212ac27d847127c624e446f924111ae2df49c186c70e1e17ec9d6413393e2575a08fc015013e009c0658224823314ec1f540d5802a027c013800d01a63a4a04fc015060e) (ReplayFast.packedGroup 6 0x3c0a136d3e7063507260e180d5003209b418e848f03922bfcbd482d9239a5f24bb441c98a22129439f81c8863b2bfc16c84d684db035400c83db0386035400c84ad063a09b481684032459123ea2b88df2482492cbb443dbaade5ea481f431da7ce5cca06ac0d504da070c00c848d063a123c2808511092e16b457f868705b2399c3ef9377096a01441ed8bd0892f140457f82d9092e4aac4179241080602d224bd5711e09123e2888ea90d0e4aac733882f0fbe22cc25a957117a23ac42ad84fd27c90c76246801904da03540e1831d2f523bca18ec5110e7e0c6c25281c983922bfa06ac1c304da006428880d509fa16b457f97a90d0e0b6473387df092e0c74247896d2482237ca3b9190891f123c814431d89fa00fc95582a5105e0c744c6448f807e12b4247898c892f5ea4b999096863b1294459839b17a103560e1826d0032035457f97a905b2125c256831d09af5da46748a06892f125cbb4883d106201da247c2a520310c76ab8848f063a40ba24bd5712081123e81797b5080701449bb40d58032144439f826d03861c3420181d115fe5ea434382f301aa12944a1944725ee4884ae840d5860e0c6c80e803f0a02014ca49945711c2237c4718831248220acbba80b3016a512407a842b04d20352201c26d091a035a1ecc5ad09fa01ac288868729d2399c25184a50fbe156c9fc41c3803212340e18e9b007609b479e805315fe1cf4bd482d91f7e517c256883d107e194c41584812f8251221cdc55b0c01070e0e1826daade00620e1c0190a221b3c0e18403091e1cf4bd4868704da207c1ec8687129e18f49bb84b525820e6c35b448f80a6123cbd48aff0e7a0b64136945f095a20fc41595712f6a3eb2247d7a908461cf413644238956125a201c48d00321444746850115fe1a1c16c8e670fbe55c49bb84b51d3a01445e885ad07b7517c2ad978c8387070c00c43d9aae23cfa0e1c5110d9e1cfc588868726ee12d40e141bda6ee01b40de426d9e7209b4ab88fc084db014c28085110d9e16b4588868705b2399c05a82638fbe2104920890d11be1804ab6855b094a2f420e4c6871286070e1799447037b4bdc91087932ec5006600c8153801a46ca00cc48d08ea00640de822d02a612b40cc94812555066600690a682a7123400c8475037a0664246822d007e146404b800d0d9e1cf41ec826f25560a9441b8835141a242c9318263094a05a48fc826d02a60c64c2287350e6e111c22a86890fe641bc09181c30c5a06cc3c98d9f0392372a0b4d26d0b5605a2131d2ab106a498c152826f0e7a00fc28c80970d9e263456684c3001e21dc31e91a909da5d1c13187b502b6057c0aa85d720de14fc247801b218e42ccac1906487b31cf436791cb23ae13b4131845707b5066623a848d003206f400686cf0e7a0f6425290a703324aaa1ecc4fd007e0f644c641ef894a436cb2341bd807e08b40f781bd042312b4065972f20dd06f636785190e7e0bd439b972d012e0034065868920de4ef40ad883524c6098c8fc87f30422070c20191e9037a1f04af7910488070b04a544263a4da5d1c2d5859e845b003476141ef807e13f4065973b20dd054e16c84230625006600680191ea64aac41888e1091a00340a981ef095a14920f7c00d01ca0b4c81e84e12091066641a9263020a46a20a9c2d31d5903e6116944a803312340068f9d01f2054c00c8f1b23aa48240cc973323ed0066246800d1f3a03e401f8019034a3c04815816121f2100c0f79780834b0c6c2568ed51d5a055428095c2803312340068f9d01f2054c0d284e9001a1b3c39f84dd09ae5e040aa85b3106a498c1318503003240f2281c5152f0220d4931882f248216cc0aa873f094a00fc367850100a64b840c4896d20de0b6439a87370fe61fbc3448683170a04b2131d1f904c65d1a26ecf1d00323c420d2c1a509ba13a68e591d709c31cf400c44dd8e7e137481e80192091137626e852b2f01137639f84d7a20a006488541a59e3a3c4478081998e7e00620a9c00d02a6066478d973323a9066627e803f098e12b4a3b831b131a238c654902a82a713f4006803f0d9e066478d904723aa44248fb805303364b840a9975523dd0666006803f034a129426384d7205643e4a26819889af16b4367873f20ca5e040aa882f106a209493181692079131e76a949f1d59069627e956d131a238415088312eea4ee488240f9801a03e48539615063503e600686cf098e06948e580f923ad069600681a5235104b6316812c834b1b3c0d244c7801a00fc36784fd09ae47548e585ad0e7a131a26bc00d09ae1b3c0d291f689af00348d485ad0e7e13f401f86cf098f131c4c680a1094a20d49318168898f0a849dc44ab83364eca24bc4ad08de00ec02980912ada4ecc47088e3033a067c329882b297e1204a24854104e209a410d93a6834b2f8416081a4892b1294ab644938c9a3f1a246d35d08ed122628081930c0511e66d0952288ef003484c4475801a3e72238c50123aa216c87c44518c9a46ca211c3d91f391036022834488074754bf790f8880345448cf82a323250fee2808fdc87d3057cae1423b833608ea1f3d77b22be0aa48b543e5890218f4abd43df854a35d21edc15521f10f66152919287a313f42809048877f2384481969a875730347f143a1858e56ea1cfd26527dd0e6637f840f25d9))) (q (ReplayFast.packedGroup 6 0x3cec1a08f68877b047c1de43cf9c7e32ac1e78e0287b33ef40af91f6877f467c1df919287931eac3ae85390a6a16921dfc2a91f390ef60a092ee85075334318410b821615d20d0c1a12ae21cf428886cf0d0e0d820d0c73d0d9e006433295cf0a221a1cab781a105064b021dcc1fd041217ca0e4cc6f03910ed603284b7250d0ece1d69041227a062488343ad86e240040c58ff686fb1f241d6841080ff01fc73b43798e061f3c661433f87260e8218ec03d00823a3a0d3c1a702850c4673d8e79100238ca180d2f727020dca162c1fd01bd0a667018def079238fa145c2c51c660ef46fc42859956327c1de8c8e84ff069caf481410b921e94213811e848b2564a9683b0847b37cc11e83d51ca108f660f8d0b1896389211bc9bf1906324c1e18c848447128c2bf849e83ef35746af8d5a839f369cbcc8e7d100238d20e4ce8505f61cda0cdc443087e1cda0b0c34305ea035a076ce7b1cee200c719402f8e7e0af4381802f033605840769248823b04746b982851be20f14702419b857a1cfc1b380f9137a08dc3814161857a05840f28300805f00bc39f82bd0e064f3411f80ed05e606a40e740ed84fe0e8c3a5402f8e7e0af400d802f01d203b411e82450cba0a2c13f96b3121d05861da870281f31cfc17980f8823b111c7458d7281f34e4421b83428103107c4de8702804f009c1dc802706ce10c495b8418804f105c20a838b256d0066006816122a212340b0800d1dea009c00c8161001a020407c84a5095a4b2c8d440f986d20724367873d06ea437c04a842907a246d408e826f01f209bc01d8bd9033643ba08ed0f9205612ac8e54081801a05840138019010204740fb40818d9e009c00c873d06ea198cba382230101098e014942883ef0da40e486cf214e09bc01d873d06ea21a407cc0f9206d0726367873d06ea0da404a842901a2601c19f90c71fce0dc49d990ba82c3006404a802708520eca07cc2a304c5009e00680272112006407c82cb09ea025495a8161063903e6013800d03924542013c019004e0b2c07c816189ea1b3c04a851507fa170c1be40f9891a00340b080f91d85058607c8019004e0b2c27a800d27723d9431e91b5129e46a207cc3d90031009e0e480270531030e29f825e804f072400691b30032030c07c84f50d9e025428a83fd0b8616ac2f584570076009c0e4848d001a1cf42008a1d308219543bf9495233e07dc0b0826f071a46a20b0d0f92396055c0b0837883ef40f481584ad04de098a07cc4f50d9e025428a83fd0bd61cfc16181f68187009c0e4800d018646cc39e8019001a1b3c07c866325965d1ca4a84a50f6a14fc8da825f877e55b207cc00d203e46d412f811d01f1097e21191ca818700340e480270076006427a82c31eea18f40619047067e47dc25695cc8187006400681c9004e0cfc80f91a9084646d2013c00d0392123477a800d039246cc12f800d00320724013919f09ea11742e180950bd616ac367873d143a61043da8311018641ba188c26f02ba176c4838a0d2989097e0068019039203148c94027804e437c00c4027801a072424680271de9047625691a8804f1b3c00680190392146427a845d018a1004013873d232609bc04a811d308218f443c91a8804f00340e4801909ea117424686cf0b961724061906f004e3c6c78e8f0b02ba1cf450e98410f6a04c2013c1c90032030c83784f508ba17242e5800d018a10042d58519091a1b3c39e825f143a3d94c2087b521660f6c137844b004e47dc2568a66804f112c0ae85db120e24245068871062221b416c818716e202a401343dba3aa472c8eb815d02c255b44d093ee87b302541d9c4f5256a0c7628886cf0e7a1a1cbcf425f92b254b41d941f580d65db42bf84a283931cf41ec81f50392006404a84f5256a14443678aff0d0e0c7412f81a087b3006404a84f5256a07d4035831d8a221a1c73384a30f5633c20fbc705263657aa0fac73d00321444367809509ea4ad42e397a08393006404a85110d9e1cfc27a82c3256a57ac207932281ab110c9474019891a0034367801901aa07247c68ee70e7a07dc0fa955722e107d68078501007213c425697330a920f9c4c640d581aa07d414cc00d091a3bd2136c19302b24aea0fac0d5003212340fa85110d9e1a1c39e8731103e54cc2094263889a299a0fac51101aa006424686cf0e7a07dc3438e67103e104c0108943094a0364bd4826d1de5035600680d51f3a072600c86870a22399c39e86cf103e104c010937681ab006406a800d0392555c8d441c983ee1cf401d84f10d9e12b4b9981f481ab006406a848d039203620fac5492ef629b441988d107c907260fb801881ab333406a973315fe5ea416c96f914da20bc920976920390356367873f09e2025c17a81f512c5006624680191dbe006400680d522f607248088aff2f520b648b99769095a354a0e4c01901aa0034ab7917a81ab035400c81c3801a454206ac01901aa55bc0e185ad09fa144457f97a90d0e0b648068e6704c65da20e1d7a92ae245d206ac019095a0354ab688df2482070c57f82d92ed23f720e1c3d901ab55c48aa4019891a00640e180d5039214443678aff0e7a1a1c16c881f2ae23c8c27e831d094a08bca74849f288e0dcc75780510f2602d4bb1883d053220c49558f02863b55c479184fd2f523c4c01f826d15c2) (q (ReplayFast.packedGroup 6 0x4e2033c1c100ce15cc075810d024a037a04fc66506e6091c1d0408b803204bc268866513a21cf4163802f06f20204043c5670831020639e86cf005e14640408c6f003227440d0809703d20cac332808708d211941b5839307160e541cb9475047e3044a71808b2a06220437f857508ba103c2e68be504fe08042d1408b810e1cf4367802f0a320204637801903d20cac2348465071619941c9823f023e1c04268808b07620e5ca6481fd041207c41de8cc6811700cc0d3408780321994040802f06561cf4367851918de274412582c7079a0cfc1bc83ff08d60dcc4fa940f01d6048c1ed4081810e00bc39e851900320caca648081018e12349c882f9053d0206043802f00320684006873d03d25d5c19594c90cca028c04083bf1102022c074848d0f424a3c4ac80d525da027ca3a802300a2503c13384030dfe11742e6814101fa0a2a074c02f0e7a14640f4808700320cac04b89d1299219949c880ed05f2037c05d81ff074604d437f845d081e173413f814101d2091a09ac019005e021c39e851927220be41d194c90342003419580df03d203b40ff80bb077e19949e68c67028a2ad40ab8ed71f8e00e413b4081810e00bc28c808100320684006873d03d25d5c19594c90cca0b1c3e481350f6a1234947809f00462a1ca0795850d4231ac0cd8cb1034b0584862419b83f2058485d83f5063a16b47178f52826b006433289d10e7a0b1c017851906f2021c040832b049653249c882f901be199409181350526091c4fa80670ad6105209ac123058e0e849248a871e8a27d41ed40a3810e00bc28c80810032068400680970e7a07a4bab832b29921dd434e80a3077e1f64045840f0dfe362a051c087005e1464040869f0e7a1b3c00c832b04962744a648665025e0b1c1bc83a109a2492454380a306e6066cbec40a38ad614f42ca810d035a037a043c019005e021c051805f013e0a7a051c019005e1cf41e6808712b21b3c332870109a252c40d0800d03d25d5c19594c90146037c6e581ff2166429c22683ce81470a8404589590a32037c05186b50d3e1cd4124874b0825028e125879313ea1e3c4ac89d10146165c2ce820b093e5a3c0c140a38a32092c4fa86bb0e5a02fc1ad9474810f1cf471e802f0a32399c34e869f0e7a4e4417c86cf0032199438084d129620f340d0800d03d25d5c19594c9053e0be412589d10f261e3c1b98067014603ac2b5853d0b2a021a051c5190542085c3ae87b3135a091408f8ae90286037c627922503a21564045823d2165022e0fc961323d21f04045402f81461b3c00c873d0cca04d42788c13005e0c84234828700321b3c09a84f11826532406c41358e7a1b3c0d28515005e31bc00c94c9026a19940e481af08ca0e4c1c5839528ea256c06c41af8e7a1b3c28a8c6f13a2199409782c7079a0cfc1bc84d1064611ac11f940f048e15cc07581af0c3e081c08643698982608a122d0b704890d3e26c979e83d30da41a741978b8a07a20b3c167032d09f625a827c80c30184af244198a2e1062097c665025d083e2e2820e863f0a5418f44d5895a2d62255d5e720f107d628981f487a313ec1e8442789e2179a191c38b06450e9e284871a873f12d46d54011812200421b0c4b51b590bbe36d8e5484fb52b46a84225896a5a920d5c4b10aad046e1bd811a834b00bc09a80190e7a19940d281ab299200340d087b5077e022c1e88f9d284a51820d5c6cf058e1f247ed92750391069609a802f00321994a64873d0d9e0f34a588701099a31bc7a783a704aa51d406c80472afd04d601780192b9e2704bb2402f805e028ebab8018811747dc7de91e923f20f641cf80a2805f0064332873d005e0a54b1780190cca00bc04594c9026a036c26082950252089209ac02f026a0062017c019299200bc06c41619ea6055483240f98a6e38bc2d9910a81031cf43678360805f00340d0801929921b3c60984f1098e0af439e828f06860584332808129c603e4017862d307a06ac0f28157198100be00681a1003253243678c1309e21cf433282bd279a5b0401792ef095503e600681a10032532414786650e7a020436084a5057a05841a196c101f20bbc09186cf182613c42638a872492573c3da93cd13a25c9cb5783792d2a0dcc2b5853d021a14fc0d781a504be0c748fc408180321b3c60982bd0e7a0a3c3328a8724921354bb2879304fa02020abc42702be055a263d1f71e365ccc7e344aba352584c18d834084fb0064332873d051e0af4b6080f9001a06841a182ef0f260dcca64816102462a1c92493cd2b9e2744b9383792d2a15ac29e810d0a7e06bc0d2831d217506963678019182613c4a6481a1001a09f40d291f706363f1a0d2c0192b9e1ed412f81a484fb1b3c00c8c1309e20684006827d03f307e48fb427d8032573c3da86cf182613c400681a129920694098827d1ea612b426341a5803253240d0800d23f206947e4415782ae3da224fca73023d125e3178129141216a2247c7550eb21f62200d6470e5a1002144d62b05123522246d28f088611044b5443989ea5e9221bc62f1c6510c62f486308853271421c8732884f3ed487f815523dd107e1098242883306cc5ca4417808e2a1c94a441581d60432209c18321664bbc64b8cb30786329a201cf0b159a3ed2200c62d1eb90f96999935487b715ac08643419f92) (ReplayFast.packedGroup 6 0x27479a87e509fa148c46f88b328563d8c3178e7b13e2566a04ec0d5003200ac00f807701461f9480c803f09e202746ba40a389fa456405190af05a63e9207ec1770c5e0e7a03bc01f0056006403b80eb09fe455407e902f1b6e3cfa07ed19705a63e82075d1e523163f54169905680ef13f401580d500ee4064046cdb71e6501de06a8077008600ac00f808d0fca13f407582e107be003429188e111ce237c4818653141a24ec92088b319ce2cd49be925b0c6a13240cf819d00b6180433f8925124e23fc7cf80f9801a2864b4d84830f6a18f445a87030542543a075c0d500ee010c015801f011a1f9400c8f9701d313f40e895c31aea052c15082af2ef61cbc73d81f3041203641028d271c8201c461a819f033a0e0495e40d5803e401c015801f00ee023427e80d90a46239c46f893b1166420c170800d2112029625b83a6811b00640469090814740cc6db8f42811b00647f78fa500860f7c8574089895a014c2de90ae80ef006400f94df0a462384418914f005601dc7cd402b81a20224015808d1f363e8400c8f5b01a61f9402180a32ada2384329847f090214fc31e862f026639ea051c4ad1d1d0236044801f1f09022601580892e6602340698ef8811b5ccc0208019011a1f940518d752d0d028e278809d85421c84b77408dae66034c00c8eca811346b400c802b011a007c06994df21861f94044809d206a509473f409d807e5be46ba4089a2d2403477280390112148a046c4f10fa605dc16095eb12ed0226ae18d7511ce0f8c1eb81a28057034c0154087a8d62444a15402b803e0064043844708c600ac04e80a501aa13fc0748e951d3a3a6c29187c10fca06e2015d4df0112148c47088e71206242c015808d1f663efc7e087c12cbd021e00f8019010e028c04e80a501aa3a3c074cfa11f3e108c79940d589fe5ccc29188e110625b9ca3040a581aa5ccc7878f291e4e0abc052409d88de027427f80e91e623a447c88f8f012200f425680f728425b8cad140e980825ccc77183e91dd1028e043801f0582028c07480eb1d26010c27f800d003212b4a3995a311c618f438189f101f23cfc7e48ca9096a362a07cc4ad28e6238c00687e51ca636c465484b51e7503aeb998eba81d33e14b998ede8147007c00c809d014603567a18e9f1fa2108c7ea40a380325ccc77e409d9f2a5ccc7764087801a007c00c94df010e022429188e111ce237c481890b248222cc015808d1f663efc74b8f391f821f042d680530fca5524b4d88071016517c300819f033a28641c182e325f9023629188e1106200fcb7c80a0811348148f692011e323f148bc87c102be00ec29b40879f36006400f94df0a46237c920914f058200fcae1814b0e5e40740e891b1235a3bcc3f295492ed2390473d819d05c608140838c34805745a48ba9173065a3e2a00fc02b2ed6007c95c84f5003205d444081fd059253344f880ed0eea1994942407d9c7611f4716402f805e319c6b883c71af100be01783dd0796379a017cc9f078a323a015c01f013a1f4c3e3808d003227c4015802f011201f40439503041207f40f881db2c0a2e6c1b78047092e618c99940878c5e03b2017c09d0056007c3e687d309e20234023802f003227c433298230d7212e428d80a30de2021c0cc844d01aa09544e0841f0d1d03560768b2908bd028e33787050da21a3a015c01f0fa602345398295011a011c017801f0032199404f82430de200ac10980a322810276046809d011a011c017801f00321dd43328295013e0b1cc0786ff14e61f6412187a500560ff4051c3b50a35027e14a84c1082d027614a8368811b00bc06c408b896a0c02040c569093500be00f80192eca00bc4e082bd0cca1f4c147968506865b7cad0402faeae00ba033c7a707e61f62017c01f2eca270400f82bd051e5a14332801906865b7c01795a0806738bc26195c2805f0a3c15e86652d824f3400c80d3003e1ed43e497272d2a00bc35c982304ba129425a8241006e003426381a501f20d02017c28f06862a1c9249685011a0a3c3da800d005e129425a85910b0a131c0b0834107ca00dc07c402f8f6a1aec1308305087e00bc0cd84c702c232c2017c02f093a1624105401f8cca019c278870109c652c4ae782c9003e0f3406c8033010e06641dc844d086d019ebab94b100320b2415083cd0102019c0438839041207f40068523198239e4470808b07b10206a5882c905420f34ae7801900ce021c41c8081089a0bfc00685231b8238fc4708c2501171f0441894611f8d021e006919e8103463c00691d523963ea405291d680cf52c4ae782c90cca007c06c80338972011c14a941b304500be2c085970939007e266979c80330064017832b003e1b3c39e80810146532414f80de803f021c36781a1001a020401780970e7a00644e8808b0dfe08cc3ba851903d2019c00f8be508ae11741cc80a3074606cc0e894c90496085c3168123025a02742d18e670ade1a841b98a0f00664bbc8598bf5196e31046258c88810f00bc04086cf0e7a028c00c86650e0213440d9824b0a322744316820f010e55143ae879106e6091c1a994750801022e01780810032019c367873d014607a433294b1279a06cc28c862d041e55149768247047d019e367873d005e020405180190656092c4e894c90cca0b1c1bc808b00ce027a051c51905f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e6c161872120de0234858844f026a061c9ac83b2811b0b0c1ba8179011904d669384791c8104ce04a84f106ea1f4c0bc82cb09b607b42128702823f00647d240f989e2197a03bc061003e00643188077011203e4837812d077642bc3f28e7b020e1fec3fe95ff0fea27c408f412d88d2179471940f9a0de04cc07c408981123e9c89591d309ea1f9473d81070e420b2c2f24089811204b4099c7e5025f39ec08387fb0ffa57fc3fa89f1089e047e22484431c221e546e5811f1a3504b60628fc4811344fc7bc87e509ea0b0c3908e7a80ef022403b87e51cf6041c3fd87fd2bfe1fd44f8841b088638443ca8e791b96346c1e1906f023f062c0eb83a9001a30a445d85890b2a23ec7328a191cb501de8578b9d173201dc7c19145200a033c76e803d095a108c07b899b22361b0c31e84388113430c3f28e7b0ff61ff4aff87f513e254bc22187ab1b9a346c1d98c252b9e022427a82c30e4103e606480f91dfa13f4894947711c2240c0628fd112c23eea07cc0c91d960b044a7863d0e061f3c3e480c5001a3f346b684b50d0a33aa03bc0771d96028e0678f5a80ef13f4a3b88df248255ac7f7406189fa007c00c806101f201dc05190af001a148c05b90a6814b0a84a3040a3808213f400c80a301f641bc09e8523014a056405b90b2821b148c05bc51300d61f9427e812c8147010427e80b680ef03e403084fd003201dc8e987e5001a148c8e588df00d6144c08f407789fa007c00c80c921861f9407d906f0a46238446f88311166028c097806b0a2601dc08694e6825f47a478881591639028e07d84f100320b0439080a31cf504b646f811f80ee539c459810d85b219dc4b1943b094503e603084f1013613f400f801901f20434020906f027a148c470883128c20a8439080db014a5ae402dc4fd0a46237c4599241001a1f94be7819329e6016c69394590c0a181c6d0952305ca16d42b18e411202114c45a40a58582010429195c311c2052c32980a4821b007c03080f90136036c27e801f021a447c29188e910e23f9413690b0821b1f9427884fd003e00643e982c12bb2569439086c31cf6447c006852311ce24ec38a86771fca5f3c0288223235103e600c90c3215e010427e8019016f44a429195c311c2052c418865328c20a8419980a5abba549c62b4061803e006431880610fca39ec08387fb0ffa57fc3fa89f12a5e0db420d84431c221d6473c8dcd1a360f0c052896320de1a3c229818f031639c4a9882512c1102967088e7907861f9473d84431a361eac04d80db2b9e02241d6837100825ccc05281d5027902967ff95911d4502263a98367028a0614160835d06f9018627e801f00320184044804109fa44a404ec33d2b85022689f91d3240203240ad8f190072570a030c01f013613f400c809d0082036c04480612b85022604d80190582022406b409d89fa44fc822920129c2064c0ad942281130a6c27e907f067a507c417883524820bb47f78193016e077c16c9336803f007c84e40778a2601ac28487e511ce237ca73893b116619dc59a84a309920e6a00fc0a50056007c00c80890ff65ffc4f8952f018e06c44b1822d12c6142401e84ad001a568c31e98410e060a8403b8f9c8113029401587e5003e027406387e51cf608b404494ce813b142401e84ad013a5082052c01f003202943fd952f0362258c06ac00d23510296015801f0fca39ec00694cf014702248d4409d83a239ec72985990b2e15fc61a8e891cd609ec98c82d48113539c33b81f480f71f4c1e6915880ef12b44c840438032466a015c0192141009e73f92671ab1007e013902300f60064015801f00ee009c02180cd09fe148c46f9241174a3be203dc02b004e465a021d20523ca462c82b85010a46238c066882b1e5212b4a25402780ee007c27e808900f603340138043013a406c226852311ce283480382a3063209bc753409d804e03340ba84fd05c2027429188e711be2834920937d253a061c051844d07220c5476782a104c5028e0668ef0813b523c5d2402782ea13d43e982cb06ea57ac38186d30be6059c013407b81121f9403b801f00560064021809d00f61f9427e852311ce242c80d9513204101ee27a82cb00f61c8473d8db104120c2c720409d8fca13f4170800d00f6027429188e111ce237c4818653141a24ec48592411166339c38c937d174a496c31a84c9033e0674000805b0c02028c1c8867f124a249c47f80f9019a3c32051c0a32a26033477440a3819a3b8a04ec2e10fca13f404e839129c2237c0669241174a3c2204ed17322d2538446e951280f713d416581730e4239ec6d88dd90412265472097fb061e359a021c02b203200ac00f80770112452c27e801900f6148c46f88b32856153c27e852311c2194c471804308de02442568053276652fcad18869033e067413882690436205c29693a480f713f4a7088df2482033477f805300f502369e18c56811301dc00f802b0032022400c8fee811342448d880cd01123b2a03bc0771f4200ac00f80770032470c8cb84ff1b6e455203bc077003e00ac00c84fd0146035404e80a50119041e73d95ff1c65029627e8db70b9e0744170800d0722148c47388df127649044598ce7166a2e9492d929d0c6a3a4c02d867f123e21740b18107014a3ed2083c17705fe31ea04ec0190056007c03b80a309e2) (q (ReplayFast.packedGroup 6 0x570c09886df000506ce0068fa883632e74a1f41afa6ba46a20d6c03d0719069e0068f3a834704a4317816b285255744fc9791099d068614a8d30833f13ccc23419b88da2e920a6c14d299d063e83e93bd1eb1062e060935d208905e6288965c821716a42d385330215058e0b1801082cf0a441da40f7801a46da004c44b03c1000e001800901ed058e4a385fd26f90586006849282bf133424e4159a8fa3dac4b141578d8a03da089c15f022505160c49620828315f4a6e4139896a1a1cbb186b704ce18f426a4133826604148094133ae4641040829204823f1534343889b04620d3a082c3a504ce0b8415689290c7a1aec33b882d126e24f4418884512b9040e0238295076903e615386492c6d0226170882c80cf00348da4059855a1b14170850d12520e9492d894712a24df4a878717049e535c02c842f1ef500de02d814500ce022408290eb003227c401b800d01f21f940ff820903e6036466b8e4102061f4c3e685e320b255541af8dff07a642ca081c05b0112198c27681392aa612ec09a857709161c14a3e801b07ee05040d240f9801a016c0a28067011243ac00c803709fa0b7c0819553097615dca3e80d880cf00640a289f11cf61f9402d866321d61ed401b800d00ce037cbd992cb292a41bc252853f01f2097c9064067803205144f8805b006e555c03340c383565554289978480cf003473d87e50cc61ed400c80672f664b2ca4a920d094a030a033c0191cf61f9400687e1173643ac27e80d900ce13b4bab955302062f94289840e80cf019cbab95530976040c2bd947c820746047e68db723b5022604486fd13ca07fc2184089809a616c2c58b5e80cf0eec73b80ed080a0ffc1f681f1040633046fc8e111a3630a41bd8767020500de02d80190112019c3318133020a39ec3f28037023e1c0a082d5570c6100deaab90df2eae554c25d838f17ca1b4c01b40678112016c2768019020a1f9433181331cf6051403387cd0bd2178c66b821d20b234f41af90951c420f1c6ff4067828a006402d8133060e019a0a2c05b020f04d4ba34067841239040ff8cd7020e0f4c1e08dff1c421e04033413980b6198c00c848f2aa612ec2bb858d0d6e1b04a3e8258826b3b34aa9411f866a0c42082c05b2aae047c02d8019020904cebff89f12e8d041615080d12aa612ec76680379eb6198c276848b006e028441a9263020a434208fcf1500b5041e72081d1040a07cc61a8d270702108407a92be81135b6c02dc05b213901f602d80890032470c03e91a3235a3e840ac811e80fb006402d91c3020e1f4c09994cf11c220c4329807d1f4104ce02d90be825f00f4ad8412d83122304a67411f808204f2083c05b1f42016c0448019238642fc020813d02b646ea05ec16f0b8213c4491802901ba2dd40dd80bd080d01862ad86770941016e00f801900b60c1c030808908aa003401587e5025e18c4083813308d239043fe952f28ce258c6869607031643ba083c631060e006409c84691c821ff4a338d0d2c0e26e207cc0f9025903ee0c98fee811b5ffc3fa87ab07f9022600f906e80f7239c46f893b11660e9a030c05b060e007c030906f001a036c04494e111c2239c4188653121601ec05b96610f6a3e7403ec4f100825184a0f82a102961c0caf5952880f75384474887111be22cc4708831060e115406d8097001a13c427e801900f63f34289808d01f611a47dd93f701be3dbc25b85c128fa38a41fe85810aee01f4bff86ef1c7903ee27880190fa6037c25b947d0ab615dcb0595871edd0236083812d1c661f7c3e98eb700fe3dbc1cb818b08d610d468d407b9b6e518403d832e8113007c02d83070032036c861800d00ef538405b91a880c3007c00c863120de538409788e10fca20c48d88fa5285a46fa02dc01f0032018403b84f100b6022488e80430fca04cc8c784690bca39043fd87fd2ffe27c439083670e0208e40b0408980323ec406d84fd001a148c05b8fa880b7016c062805b0192022403b84f100c2007c00c906f011a047c3f280fb026a113c0a282bd02ae1fec3fe97ff2bfe27c41b388e502c1055ea388e40828b007c03080770112016c83780c9011a047c07d813500321f9427887211b621f942278e41019213f429188e111ce02dc19d83290ca6242c74c8d671bb252fc405880d129e09343b58221291504d627e810d1f690236aee863d129e3a3a02dc07709e2007c00c808d019e0b0c39081450fca41bc099805b089e04d4720818b0326289c61a81d319ae05bc7ec405b80b63f8a0a2c0cf09fa41fc29188df24823fbcab58eca811b01dc2788061003e00647ad87e5011a3dcc0a282bd02ae1fec3fe97ff2bfe27c41b3870106b23e640b0c44f0531055e3f2805b066a3cdc2278e40828b13c43f280190e4213f429188e71216016c79b844f10161ed438395a50d860512046c4f100321f4c16095d92b4a1c8436186d30da202340a2ce7b09fa003429188e701ae24ec38a8677028a121479d4145af9e01441118f9c811b3cbc50482f7038e0dc4693408980ee018400f801921861f940468fa722560514044813308d2179472087fd28ce3434b03818b21ed051689580192052064c09c84690bca04b46869467026904e60bc82cb12460372046c019003e0184861808d01f6031427e810d1f79023600c801f00c201dc86187e509e2) (ReplayFast.packedGroup 6 0x2b6c33286ed06aa4edc17440fd80825a2405084a5105e4904a2f8051250d00b6016800d2dc900b6013807b003e00b49ae80fc805b006402080cd005a35d2085c2a9158103f60bb89d1052a011c094862f09820604031895b06da593c19380251b66149c221810b099a134c08a402781fa009c0668f9a804f031c07e901d01fa04cc03d935d184a14040b384b92362453c0ed8027235a56bc8ce40fd8266031c07e80c726ba12e406685f103763cca07ec13300f6059c0f8900703520aa407e914c83e34aac41888e103e20b4ca67902682cf059c0f8d35d0267035409981ed819a11d2099c0c700f604cc00681ed2b5e45441e88db683db059c00691510266010400680192d02028441988d1106e27a48db8dc300f504ce066800d077e04cc02080a1106e27a4006801922a2467c8db81e98c925a72099c00d1fce04cc0ebc00d219501ee066807a82d7003480f407b818e01ea0b0c00d02af36dc84440118a0253842d6801111bd01ee03d8f9b00f63f9403d80d500ca04a44ad830880f701ec00681571f8e3cf4280937b096e3f3c0b081e91fa10586006935d1f8d055e006807b02ae05ac829904709fe0194094895b02c105ae006807b02d6011c14a83b5236505ae03d82530351016690594b5105e490441b893b141a01649054157801a01ec9ae91b280f701ec0ab801902d63ccc2f884b903774dec29188e711be24ec4598fa505c20e9c7d0416b80f611d20abc01f0e8a01ec9ae847480f711dc08184770972055c00c807b2b9636dc7ee407b8a024dec1698523212201ec8464157803e055c0dd800d02d6412a0ddc1bb008e0a541da800d02d643220ddc01f02ae03820d2c2a71c91059e3a2801e82c336dc8084157a6ba1d12016c93528ba3e8a00fc01f21d600b200fc477005a4dec00f4133801a03347a982e10a0200341f381fa81ff0b848dc40e1801a0b4c844402d805a427a04fc00d1f96412c169917e805b0334016864d005a027c0708199025201240d0409f805a04a40708049001a027c3de81a12365027e01684bd018e04a407080ff013e003425e81290092256c14a866b03420094b208351034a335207fc7dd126a2ab204fc2950cd6027c204931081c30334016864d005a03fc25980c701c201249bd83b502023eac0828fad0f7a148c47089032d3614fc4d49551099a1a544354101a1060acc01f93e91aea20c4ae2902e81ff03840dd80e10366031c07082b3007e00346ba902a81d700347c640e5801a3f1c06380ea81c300b406384bd0c9a03940708f311f1e1404177817a81c3039401684bd018e04a423d8071054e0404bdf937b04ce04140bd80ff0a46239c506831305c24d7407041058a0213f479f410181ca00b425e80c702c203ae006817b0a023cea072c02d0c9a12f406380e521160ab41fd817a81cb193401f8e6d1b6a0394074d37b237503960068450805b033401680e523a20994074800d02064762074d165001a4764bac8faf00824dec8f1935d23ce1f9407440e5805a0394094804703420662072c02d01ca3e9c8ae803f2f2635d4063902881cb00b40728f870c9200347d4935d1f620bbcb1b40e5aeb200b400680e5205640249ae972320650396020967d1ae900b601680e5008e04a40d080f681cb00b40758fc322ee00348fd937b01ca480a075c02d2eb200340758f411f9614049bd84b71fa64d740f48fd681d700b4bac84c101ee4dec9ae80eb09ca039482a40eba6f614046db8523231201ec8c6402d805a03ac0808501001a3ef49bd84b71f82148c9ae8fc500f70b8403d40eb801a00b4094810501d6011c0d0813281d7055c9bd80c701d5055e0068132820b04a4082804703420352082c4c1020a03549ae82d322f104ce063903c81d74034820803f1b6900b6075802d02521304099806526ba256cbac81571e6203e47a14157a6f602440ab81d703da0a9c0b341edade23e447ca81e985c2076e03d852282cf5bc429188e112e2194c6e14157ade211bc0b382a71f22055c7ca41d79f1e03e47e8416787d639243248f94826711d4075c0411b6a5d6409484c102ce01949bd935d12b604cc0754167808236d415694611066234441b89e9001a05acbac802d02ce411c8248dc3201e0d1c0da806282cf04a41569461105e4904006816b005a14040b3895b00a202cc0c383472365059e15694611066234441b89e9001a05ac01691b31b864542016c02d04ae059c7d9800d1f7a4d747e281a399b65ac20b3c00d005a04a40b391e900ca031c4ad903505a645a20b3c129001a00b40b38047034242ea0b3c7bf089a0034016825705ae075c6d787dd02ce42ea016c129005a0aac9519453008e00340d08fb4805b068c016862f025200340ed8fb500ca256c16b8d9e83b704a422687bf08ea01940b3895b03af0b5c6d78d852a722e443ed802e805b5d640069461106223840d481d7206e4d74016852283af01043df8dce835301046ba41a38fba068c0d48fb7001a1efc7e38daf02060b5a0d4c7dd2eb201040d487bf155906a66ba90388347130409487bd02d639e46d78e5105ae129c02381a11f6a08242268e3e82d701047364167818e17040b594eb096e068c0d481f11b0a516c0b382d683ab4dec8c941d388c2116c1b9405980b248320e4c5012da90706b1b85d905425f9a0ddc00d22bd06e60ad84fd2afa))) (q (ReplayFast.packedGroup 6 0x198c00d8555020e1f6424786d3081e0dfc0f2836481ff196c336855109da4fac9b740fdaaae3e7a077c52311be490405d40cd9686005cbc487d0817741ac869946b1fd902d61b89548815702dca67407f811a01fa036cfb1016e3eb2009c013212501762ad9241116602d430082d92c8500ce92080328027004c75d4033832603f438894588027425c0818033018a425c081803308ee004c02e8055019612bca3e855b2eda55840668187299e237c83d88b30229017606585cf00ba096cb6d96551eb1017603680cb095e51f42b495610a26025c27f805d015602ec099811721a502ae27f80970a2612bca3e856900ba00e42b8855b2eda5584b01896305e23d1483e93bf105e20d445992630d0a1e4cc1397d7167e199c1d7968f003647040ad85ad0a6e180409387b50fbe14fc63687b280db12bca3e85690a26025c27f8f5900bb13b4160805d090e14fc766852324da1c2447085ab0155004e27f85cf00da1b1402a84af2eda03340658619299e238446f88310025033633b896305b220b449d8cd88027061c2e78b1d00260cdc86c81311efd01b627f85cf019612bcab0947d0ab618640368187019a148c47088df106222cc58e81151fa50336257976d0a26025c27686852aaa04d43a18e31081e5d1a02ec4ed0cda0172036c1850c3212bca3e85712eda144c035960312c60c9417883291e8a1e4c47598270cce0d7c1ce8583198100ee25895550cc65d4a019c47709fe00cc01d806d0a4623844b880ad895e2d7c045c63d2e0501b6bd99024807700cc02684ef012a11dc27f80530962528c29f803b01a20afc2cd89e502961764036850f0ada4e1c9a084e30f52022c313406da24a5cdc878403b8962528c29f8b5f0c7a13bc13c803b00a601342e780d100da03340bf80ad054258da036c4ff00da148cbe788e12346240ca3440cd89fe1c34066808b830e11b4059406dac6e0a844f2806d02961762036d1a301fe446201dc053009a13bc04a80d100760afc2cd89e5029612c4bd9827916be528c29f808b26da434c28788ef0ada4e1c036934109c61e8c3d487af0c4e22840e292b7086a1042045d7b3224d00ee0688053009a13bc04a84ff0e1a173c25897b304f22d7ca5191a50cce14fc1af912702ba4db48e0850f11de2ea42b6869300764e1c34a817f2682138c3d480cd0c3a061c0df858f01664bdc420839d05da53b201dc04d09de025405683352682103c9c387af046d00ce019803b1e9501be2578190807700e427f83e9212900ce23b803301de3ccc7b9805309fe148c46f92410166061cbe797370e1a3d840668fa0806701bc23b80331e66008436283bb092213fc02983eb299e00ec15b88e111ce237c4458971127649044909703016a0b8ca6a949c807700ec02984b109fe533c47088e711be238c481897112164904459882b023202cc03a810f1f4216b43f2816d0c0100ce7ef803902164204027866b051e09e415c96af249260c4266808b2b0a00cc0aa905c821700e41598d7480df5b6c84f40218962143c477856d0c5a01bc01081b52cda0c02077d06f007203ba02ed28b00b9040e84b8103021605840b380cb029244a403581b9158905260a48167818a3e920a4d07f277e20d49318513012e55840b381492435059e3f593be82c3042c0eb41498e8612ec09a81688217425c0818297212e040c085800d03d63d4a085d0970206032c085906f0072056c019410b852e042a099c039031d045e27e882f106222cc470849502b1042e006810a822b13f4aca4103a12e045c08190a0806f00dc8d140218a1e18b4477856d1402005c01089e12fb5040e08a8103022600e400c800d253635d208ac11508ed040e0818129801a044c7ce4117a12e3fbc00681131fcd00ce3de8032822b1d0425886870cd60a3c35d41138a221d043438231103e06f2081c0d10206044cb9b906e8227409c0068fe70a2201343a08687037a5eb440f410b80324322081d05d08ee4284011d571004504060c380cd8a1e033207fc2b107d503f62d6966880471d04343851126ee06f401182f30852207c39984e329410336801856d0b8e008c31393730291031e1478224813f0034ab78fbc80c70a3c3a08224805b009c326801f81fa033406381b301fe009c875802d003e018c04f80c7818e03f40cc40e1801a4752063c0ff004e43ac016801f018e018e3a281970c5a0b3c031405980b2411a063c0fd001a031c0708fe6813f009c07e84bf21d6033404f40ff804e12fc875802d003e04a407f829512b619ac99d8a8728ea2144031840907de1344269874513a20fe207fc027018e03f487580cd01fe06cc01380cd21d603f406380ff097e027e0068fcb1f1a0a9c04f40ff87a2058408090ac805b031c01680fd804e012400f80e5076900b6016819881cb1a6c3538a47099a5632016c0270092007c25e802d076a1a6c3538a47099a2de2016c02d004e0334875864d097a0394875864d097a0c7c150809e81cb3e4c04fc00d01ca3f2a016c00d004e43ac08580050c9a12f401691ef02f64692016c02721d6026c08b80270c9a43ac006809b013e044c8624027a12600b4013800d020646a2016c02d004e040c0f6402d818e009c023802d052a0ed40b5407b89fa0722016c02d004e011c03d8295076a0a540068047019a03fc07e82a1055a0efc8db81770fa6) (q (ReplayFast.packedGroup 6 0x21c00a8013013e02cc05a800d0196024c8dc40cb895a13fc1a640b58166471425684ff2782032c89340b3a37a024c0a9402f88f600ba04fc087002a004c7d1800d1f3a024e3a1847b26ea01f2043c013095a0c6c7d28013095a021c18d8474810f004c256831b0026005406b847b010e024c0178f408127074402984ff095a14840d6807311be0e149208ad128be10ac07a82e32589021e79584ff007a12b4a1080730a7e043caa540158026005401dd5fd08e900560098015007601d6afe8fa4807757f402a80cb1e8d005600995fd1f4a004cafe85f1007a005425686c528e6568c46f88e30c7a20ac01d81372be211bc8018f570b5a3294795403b8d8a12b4a3988df248223844b8803d2b4618fc322942108de3cf40488053035a01cc09f8ad128be58641c286e7085603d417187991441005600995fd095a00540068fcd24c23e3200ac013002a57f401e84ad00763e5432495ab2ca100ee930805501963dc200ac0132bfa17c425680151e86079c7ca4015807a12b423792610d8a51cc7c78f312b4650844708091027e25c426585d10dcd004e00a8eef002a46440439363002a004c0708075052e00ea03ac08726c600ec00a801323c200348ea807501564772043c03b013e021c049804f0a3213ac04b843c8127021c00c801500760a5c049800d23b2457c9f4883111c212a4043803b09f2027a049c2970365021e00a8199013e343c04f803b002a024c043800d2aae4762043c093012e021c06191e301de04348f34093801a024c7d491db0166457a049c6db2ac2144c275809709625db4a3e8551130a15a4348808d1b52119c20782ef05a20b14bca4087af9a12c4bb6868b01be0bf4220845880eb0034ab091d4807700ec9b1809e8077005404f803b09ce066201dc09f002a003403a902b1e6a343c81990090076555c818403b801a40ac159803a80eb027cb2d80ff013e00540498053001a01d405a91d723b65f3c043906e816b02d403ac00d1f5201d47d640ff802a027c00697832325027e0099195002b005475d409989e6025420585eb0c521b5450493ca802b0054009809901aa4d8c0a94099802a004c04c405b8e86016a04cd097009a4d9484d40158132005404f80d50032430428880190e821a1c25a8081037a207c36188990f1e5d8c35b828f0c7a31cc9cd409f813e005207ed1272ad6470204fc11308ed026600a8129013e00540948f39001a3ef428880230d0e55c425a8f6709363f042dc855b047500be3a1807c803718a4a7c4015a12e004c00a801b02a6032caab906f001a432c02a90c880370054009801b005e0262077c4ff2cf502662758513012e12c40d580c32eda51f4a058685013200e436c840f128a052c09e90d681c704748d24099812e030c7ac402f805e006a01dc9850c7a0332017c4eb0a26025c2588d0f035651f4a0586c3005e26142a885690c7a36a4233814b163a20dc41889e911c2533cb5686e4805f032c68789850c7a3e9436d805525fe58da00dc01b096251f48de802f06623c52017c7430075006e8df80550196448a00ac013002a006c0a9802f001a11d48dc86c50b7618a425d80e312fa052c499813b1639006e009801b002900de25897a680375e0c84d4015802600540a9801b001a00dc80f800d00f60264908965b001a45f4059c2b32e12033204cc053041a0034865862f0072021c57b84a52bda53c415a84632129021e00694370c7a195c33380cd146e13dc15982b522d500de0a9802f801a555c864401b82a6069c029800d1f9a3f24be7906f2ab2021c7b44015802600bc00a84eb016615449b284af130a2bdc00d801711b602d401b8fef0c7a00e406682b320163fec04c8ff124d2404a066d23d14d900de4c2863d26ca005c2578af70aa213acaac80370756402cbfc8fee816b12bc57b807b019a03f405a918b284a331205ac4af26ca005c2a888db00362bdc4c284eb01de026405a883d10624fa484840ef81de29b441792412ad644a207ec0cd095e4d9400b89850c7a2bdc2a884eb0c5e00dc0778a6d106e27a40d5847281df0acc15a916e819b261431e84af15ee1b6c362939b05660ad4066915500a65f3c97f40cda6ca005c2578af7130a15442758037210902ce00a8f2b1f4201d6257855126ca236c00b801b130a13ac03d807501660264a4780b4816701d47ad8053130a18f42578af72f9e3dc41ab963680eb3d6c4c284eb0aa218bc31e86c5035617b43da8cdb0dc5005681080151f3e01ec06b80cd05420acc8dd852311be49048df86c500a600e425780b3030e148cae188e711c624ec415807522a64cec335828f04f215dc543815e80eb052c23184af0416043c03a915304ce1f9499d866b04f21c542be8a87099a4a4a066c0391ae900567cf8039002a40e482987bf056a28c200acf9f007200546ba40bb8aa24d9425789850c5e236c07f403782ee18bc05d402f80f600bcb6d91bd09d600dc2a89365095e261400d801711b6026407740bb9b662d0cbc440998b8205c4ac38143025610ec0e681092a0e18dc2504037adb646f40bb855126ca12bc4c28dc90c5e0332017c02f237a13ac7d1827915f629b441792410176556406b402faaae03f401c807b005e12acae1402f813212bc923818325de1d0caaa81070aaa34f41af8037050a0cd4017409989da02643a190692aaa) (ReplayFast.packedGroup 6 0x14009830709622d7ca5186570cce01bc03a851110c208bc2be857702fa08c444d840f03961ec429382fb06ce10cc95b800500260c1c06e820b015205cc0714075800a004c025806b204a066c8e24073800a004c18380d880d700c4bd98055800a004c18380d9009701ac01888cb00620154025805b89de144c04b84b116be5db4a3e94a30cae1a4c348817d081e15dc03f4055800a004c18380df006201ac465803109625db4345947d009601ac289805b267615c4a18857700aa0a4c123869b13ea02fca97843301d901560028013060e00c402d84b12676144c03594310cd60154b12405b806212c4bb6868b00aa0014009806b0a260c1c72c82d100b65fc434d82fd29ca367a02dc005002601541838e5905a2455c13787451a59015601897b3006213b413c804b006213b400c8513012e001400983070962198caaa80c32eda51f406f868b0d0a15ec09a85770ae20054384808d00a30b340e981ce80975584018403da4822e9480e4031800a425a014c2d902b100563bf84ed0a2651f4936840f0a6647cc2e64005800a3aea005c5110d0e4ddc25a802917a1001602a8015060e08d40e88015000a12b4029850127e606b4039852105b609cc46f92412da22b42002c055002a0c1c11a80930062016c00a8055060e002c03a8005204e003404f901f02ea18bc29f93c5281212d4343937716c6014404c803d095a1484ad188e30c7a20ac31d8079146e099c9724031802a01541839786800b18bc183800b001a00f425680b3009655c4183800b001a3cec01882ad28a2294c002853f2bc102ce1b0904c813f00f42569421013313f4811404b8c5616ecba1809509e605d4be2840b0be614fc36187b5297e234c4f486e705420c0c0258d7c8127005402a83070016408400a8055060e002c0068fe700aa016c00a80930a2200f425684b50d0e4ddc5b18bd10102014429295c91336238c2a085430c7a20ac03c82670d7a16043c78e451132318431d970681270c1c0058fee80eb015403a8014810f52ac5d480510cee496c9b4808880b73aec00a8055060e002c02d4075860e164a02ac0551d75018e00680192371015602a847680bb076484e405580aa00ac00a805baec23f7a02ac02b095a51cc9ba80b7213900ee0a7844f025900be15896aa8053014402e402389461a6424e4015802a424a00dc4ff09fa479200ac01b018a006c00a8013004600bc00c809703b1008e009800d0052004c00d80230692427c02a95fd00d612b402d84fd2ada237c459803b05ea1d040bc868712c6156c2a3873280b74ddc7ea403b80aa01d2011c00d0026008c014c03b236d008e9ba801b9fbe006c02d8013095a014c01197d12139008e068906e8037006c00a805b01a2003413e901e8037004c00a805b00360b0c068862904fa41bc01185790b7613cc0b7802925aa02e2011c00d2f86419200dc013002a016c06884f3012a008c031809908ee18a42dd8a010e522aa400d4063801a034413e90ca80470034068802304fa46da02dc013095a0c6c799805b0026018c02984ad1f425f447b94063801a016c0828f9d002a004c256862f096a04bc723813f0671016e00984ad0636016c00a80931e82018c0068f3b0032021a049c00d002a004c0498f9c810f13c425a818d2aee387a02dc0132bfa00340438f3b00b655c47a1408780260034afe8f9d00260054afe805b001a021c7e68093803618a413a90030ada12d4221818725ee51fc3c9980280c700341b08f3a80b7004cafe8f33004713fc256947311be49049308053035a01cc9f98ad101ea0e1417282e313b9005600a80c50045015e03596ce8047015c011805b0032409202dc02300ae004c006901f00b61d0403180c7200d018e01e84ad0c9256ac811405b801a4dfa011c0570032004c011808701ed008e009805b00ae024c011806308ed008e006802301664222049c0d10029021e34385110e8212d409c80810f1e55cc0de4023895a02cc88997ef0046438202dc057002a004c810800d095a014c068805b2ae2054a02dc05b013e41bcbe880632411016e280803d095a0064029834b010d015e7ef8057002a004c06880b500b641fc02984ad2fa2435202dc013012611ec02d40938126014c2568377012612b48a3956d11be490407e40b58026005402b80d1001a12b483790992fde4eac080905c8167140401e84ad0695024e2808091007a12b423794732c32508409788e10ba225c409f965680af40840098057002a0344049409fa22e5f448c1409380a612b40889122810f450cbe8921480af004c00a80d10126021c04a91bd09ea1d0c95c97650cca573cb9387810a8a015a043c087013e4044828874305860034823803d095a148409788e31056400c25a805124b2362a04fc00d0bf2021c01e84ad013e461488b917b0e8612d42b69421025e01cc721876f27a9027e0438053012200f4256846f2842148409781ad00e6237c138826904364904408852d01e64d9c8914093810e024c15d828f02a600f42569003160e2a1a049c4ad0126161c8294093a2a612b493081e6810f140427f9052802b005400984ad010e0c6c10880192bfa46f2043c015010e55bc23a4087802a004c0438015001a55c47ce40879f3e00347ce86870a221d04082846f004612d404081bd103e1b0c44c94770f1e238409c8218802b)))) (q (q (ReplayFast.packedGroup 6 0xc00d852311c2240c4b880db003a00848f091dd205a44bc31887e50326346c9598e7a8043001425994a30a7e02b46c691e48037426c0028015002e006cbde80212252001425980650536292c087815b2d5a544441a82ed03ba03ec8e140218146001200dc015002e01ec29188e112e2001403284b30536292c045806509662eb200ac003000a12cc06480c12eda19dc00b801b002a148c036802123ca47840dc913280430014064852311c220c49f4808f0c62239c49d89710d8a02dc7638717036244c48ee9163231e0b642d995112e06258c87e82a10c7a06da001c3070006036c0018025002e01ec00284b316be528c31e853f2c6e008415397b9230640440a69116804b000c18380db002e000c03d800509662d7ca51863d0a7e46fc010ce490f7a148c15088e113ca240c2ef401d800a12cca518b5f00ca03943488a4b0afa5a8a00ac00509665db405380650d361a440a08a4a8007001406080170006130c26284ff2de2578c89482ad0029000e00284b30182005c00e82ad000a12cc00b80c1003a000c6db97bd22a5000eabe91290d8a4494001886e803b3e7cbb686770a46239c46f893b11663e94362871700523e8200bd37b0009005600280492a22056ca1a4005800a3aea009c8e711be24ec9208162800f0aac0254005800e01cc0068017000e001401e82971f390016003800500260c1c06c8015000e00e200ac0170042001c7d080ab1f49002e00e8d6a800f00c4012802100160f449b184bb2ace2d7ca51863d0a7e00dc0e1816b0a460054002801300a65f3c13782a7001a238446f88e312e221d4920882b0dd6001ca178227033a185c2ec91b2806f00340028013002a48240d2917c80174d8c0028013004a12c401b86870a22218427794a316be199c04a8021023e020444d85ab2abe1a9c5ee857b0cae05f43d287ab00a2013427e852311be002c027901080a30014009908d009f09bc0fb403789622f740128021000a004c00a803700a2013c8a982a704de54048104051804200945ee8037237e12c4026d4a30a7e0132027d4a30a7e2d7c31e81c1002900de0028013002a470c8aa82a704de54048114025804a00dc0028025004255bc8d68005015646c2012c021001a4d8c25d94a30a7e00948da90c5009b0054a7088e112063632012c4bb29d2016a010c0252ae201340108025000a004c00a84b5009e021c80e404f800a46c2010c04f00420092027c04d000a004c18380dc809b4dd4012404b8ce6057453d4025802e00347ce8005001a46a425d956716be18f401280050026003400a81c3054e58dc8dc4025804a00e600680171f390096002800d302246a200bc0050026005404d82ad00720284028883111c2005c01283d10a4500960028013002a0ab401c80a1106e27a404d803d004a012c27594370aa218f4ac7935a8097026c0028013002e005401c8051001a1b6c7368058804b00140098015055a00e4050883713d2026c01e84bb004a13ac2a894af2eed009604d805102a6001400980570029005e01c809b007a014400b80050026005415680a11062238441b89e9004a50dc31e86e5098a148a012c00d000a004c00a8e6d1b6a482200bc005002600541568039014220dc49d89e9013600f400683070976005c10b804f0cd6122c26880df0c5a3d743ef80250d8a2904a1c805509fe1c543b482dd0099009604d8051007a005c25d800500262bdc012801500720034736920c804b026c01e8017097619ac31285550a9a0014009830713a2037c107875c802f026c01e8005002600541568039014220dc5068051001a012c00b906f00c600948c04063813600140098015007a01440258017001a41bc25d8097055a00e40508837141a27a4bbb967522f6009622a9504802f12ec04b8a2b106e27a40319777041e18b403582d92c8e005c0349341004a13441678122804b009400b84bb2f5a03c432b896e80d700e4006926b1cda45ea031c4bb001a460493582d92c8e005c02b920d09d64b7a02bc0391cd90156935805480a30014009830701b200f40028013002a012c14b8a2b1062238400694e100ad00f6002800d235200147cd8015000a004c01c8051007a36d48d6403d807a55c48d8403d945600f44174055855a0334515883713d250e43b4893b141a0034416831304d60132028c00500a20154ab78fc480ab00540028013055a01449ba80552e3e1294a7491b080ab55bca6f4051800a012c7cd404d85025352025c01509fe0014009803910dd0056006804b002a3bd2025c00d002a46dc0258015000a437c06a404b80965d5c00c8015009a20e40028013001a055c7ce404d802a018c00280130336003400a901f000a004c00a800d1f3a012c331830701be13b4006915109fe49ac15282d903de5c7a025c015006f001406a400b8462002a00ac05500a2012c00a94a70099005602580050026005400c806b006e01ec7498db7016100de01b806b800a004c7558e9705a63b9200ac01500ab012c77d4015802a0146bd9804b009900560258efb009a529c0268015000a004c18380bb01bd00766958d82802b01342768513012e00140098307096241a433195552eda51f400e97df0af61a2c06f95611d9a15542be85770ae20054936870907920142026c0051de5012e018805509de09e40188055009a13bc04a806b0096) (q (ReplayFast.packedGroup 6 0x3e00e8001000a003c170814d002e006c02289490042007c8d140218002001400d80451292007400b800f05c200240e88629084e0d7c23485e5299e37b44738a0d2b32087c18b401faa1a283466c401b803a00241734017803a003c0a69155000200140048011008a252400782e1003a00340e880af00324dec314916b0896005c87280bd003e1bdc17f84691b81005e01d801c80230014075937b0021003e004801d001a14040028013002e006c0108065096e003c8cb4021800200140228949001a475c00a94e08037075400240178a0200140d9806526f612dc0078fac802b239c5068014802700248a54011803a3e1c0a68f908013001400080cf0006002423b400f832653843f288e711be24ec45996f3006d00263a1937b00f9000684f8007000a5d647ef8001015e026c0028009005a036a004c00108ee001c00b800501ce4d74032842d094a140484e819321421b14a6788e711be24ec4598038800f000c84b400180023d2c24c800480030014000803d00523d2c0078009000e11dc9ae90a0800f0014008814d00ce12e40028065029a14048dd80071cea148c8d190f111ce5dfc49d84cd2cc60222008c005005a004c00891228027001401691248013003c0008029007a00147a580452a16004c00d802103265384474887108ee4d740d091a7021e0022010c00d000a46d49ae91c280273d2c000950b001e140401482e1002605348d183891531004e0078501005200f4002802d0026449200fc4f30041003e01e9092800300147a58001004a007cbac803129c223844b8803300923d2c000800f004a007c002800d2eb200c4a7088e112e200cc01f8649054e13f4724904680670014bac935f200d0096000803d000a0094bac9018801f00040028f4b001a003c0199759203e01269ae9026807f2bc480b4033801a000c002818b018240f2007cf4b007a000400d800f001a13cc002804500061b1400f846f2eb200c4a7088e111ce237c4b88a0d2ba64d7c2d8900f0b8205bca84819505421b9c3da85f30b1e57e46984031800a00a47a58001003e5d64811401f800a0304001901c801f3d2c01e8001000a003c00f80312eb20e1cbfe83628063000c00280c12051007e0028f4b008a00f428280290006059436280250c925302007c003000a1754bac9008800300f40028071007e007c00d81932f9e5384006800f0002238446f88e912e221d43299241116621c4a2c8031029a00cc02482a7009d0126006804c806700fc01e801b0326538446f924128b2003405780488063006ca7088df001a0014025802f8066465200dc01b0009007e00f803f015e00f40028f4b00e2531c150800d005e064cbe794e1001e000447088df11d225c443a8653248222cc438945900620124025804f009b0544002404ba3364d748c94049800600140d78c248063064ca2c80af00061c340a69637184a19248a5402f800a00f400d401f800a012c9ae8491007a00fc00f850100e201240c997cf0a46003c00088e111be23a44b888750ca64904459887128b200bc02680312122013e3249601045608a49c284c9061a122408d81e0809b459c8c78649010608ac37583e107aa077a017c03d0a02012401f852311c225c400f86c5029a463c017914a80930014025935d007a00fc00f8501005a013489d91330092446a026c03d007e007c2808005005a013488a80138026533a026c649010658da025c029007a00fc00f8501000a00b4837800d009611a42f286310fba38dc3df916b23de19240418e488097001401e802d20de00fc0c985010a4623a44388f4b008a17940ef814b033d007e0018085000a007c9ae85010096148c0578003000a4d740c988df24823094a2c404b800a00b4001913f034644d2010c5c1004100fe014803d000a00fc026806526ba012c562846f0a0202443628523287e23844b8865322aa19249c2935f0dc617448ee404b80523d2c025803f000a01349ae80650922531c15091550c9258dcb67404d8052019a025c029007a00148d1803f00964d74026804f00a24794003921680a30144a67404f805200f47a5803f000a012c9ae91a3009a140400280450a462384474897110e2013ca8482a100a207a48c5405191ce283447089710d8a00bc0289162809f013c8f281452221013e362802f009d01461708a98809f458c87382ab08960b8426f404d800a00b4898911901f24522025c029007a00fc8d18501001a45f48eb8049854e148c49581e8807f000c8d6403d800a033c7a540398fca00de38a80610c0d007600e906e80630a9c155916e805300149bd8476804f000c8d4402580064642010c16f0be5007e00180d4803b001400180d3004d000e0018476803700b48374003800a4d74002864d000500568c9919f05c25432001c477000a43ac00e809b002a006c00b800301b6470405590d6803b001487580150006471400b80150006001400e80c101563f4a00ec01b05fe005c00a80030036036c00e86311b9a3fb417090ac80370014875801b002a000c8de401b800a43ac00d80150006449a00dc00521d6001400b97bd0036032403d801500065cec01f908e8037001406780150006006c8758fd68037001406780150006006c8758f808037005c00280cf002a000c875800501923f4c7a0803307e1005600280d3003d000e00a801700f6) (ReplayFast.packedGroup 4 0x4c00e80470032215400d84f525720b2411f8a8712b604949fe80352b7206649bd941b050602340e74015802600740e880af01b6003c0008665000a0a5400c80af00260bfc00e81d1008e4ae416494c72a121f6c090823f150e0854abf8753084e0edc3fa81c70889004e002800f00020a3415e86650e865b04a9a82130002199454380050242011c00c84c12b39003e007802b000100460328001001a0064b6740098012010c000400f801200742808003000a003c008801326f65bd4b9d801505a605348c14015ae7642a2009c011001e002400e800d0a02000c00982d322e250748bd4013801a140400191cb283a0382008c01d0a02000400280110026053400a8017003e103429188df24824df40c490f0803f0534170850123460e24a864017803a004c0a68fa1002b004c00e800d0a020004002937b08ea0054206852311be49049be818921dd0056002937b003a0044004800d0a0200542914013803a003c00485010a46237c017801d0012003c0089197001a1404000800526f63ea423880450a460d1400a4011801e002400e850100020014008804500260b840a681c300ca4dec25b91831cea148c87388e711d20d1450688712346112c0ae8317053a078a007c009001e005c1699092802f002400e800d000a420c0a6814722a1))) (q (ReplayFast.packedGroup 3 0x4c00e94e111c220c4001942d2135004e0078005002e13fc0098041003a5cec074800f0026010427f801d2e7600348d98017800a002c04b800f09fe00040018041002a130423b85132eda51f43428569084a1074a7087cd0aa6570c470814b1062029437640158016025c000801900b9000e006800b000601dc009c003001a0014013937b2359003e7a580050182002e7ef8005001e011c05780010032004c1838665052a130417f801b012a4ae41648121150e0904924823f12b6084c09293fd006a52c4ae395b905d61b4c00a86bd0d1e008c2c18289001500563c785950b120f92009c015000a003c14a80010cca) (q (ReplayFast.packedGroup 2 0x1c000942d10622384a708477000a000c00840018006000400c8009001e0074006920d0016001402f90032bc6001c020809c8013005427e8001001611dc289800300320024007800509825db4342809728fa15a420e85530f9a109400e8007008236dcae1814b06665b5c174909080130024001c00f002e) (ReplayFast.packedGroup 0 0xf003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41457 : (runProg 6 (evenMask 217) (s41457,get4 s41457 0) p41457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3959 := (m.poolC true [55] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 41] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 42] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [42, 59] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [4] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 20] [58] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h21 h38 h48 h52 h56 h72 h74 h85 h104 h108 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6181 u10 10) u21 21) u74 74) u85 85)
  have u89 := (R (R (R (R Z6182 u10 10) u21 21) u74 74) u85 85)
  have u59 := (R (R (R (R Z6183 u10 10) u21 21) u74 74) u85 85)
  have u123 := (R (R (R (R Z6184 u10 10) u21 21) u74 74) u85 85)
  have u40 := (R (R (R (R (R Z7219 u10 10) u21 21) u74 74) u85 85) u104 104)
  have u64 := (R (R (R (R (R Z7226 u10 10) u21 21) u74 74) u85 85) u128 128)
  have good : Claims4 f s41457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u64 Z3268 64),Z7072,(R u1 Z3 1)⟩,⟨Z819,Z4202,Z7757,Z819⟩,⟨Z1540,Z4940,Z1540,Z1540⟩,⟨(R Z2403 u48 48),Z5650,(R Z2403 u48 48),(R Z2403 u48 48)⟩⟩,⟨⟨(R u72 Z178 72),Z3512,(R (R (R (R Z7202 u10 10) u21 21) u74 74) u85 85),(R u72 Z178 72)⟩,⟨Z1018,Z4348,Z1018,Z1018⟩,⟨(R Z1735 u38 38),Z5114,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2619 u52 52) u59 59),(R Z5852 u48 48),(R (R Z2619 u52 52) u59 59),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨(R u91 Z544 91),Z3724,Z7347,(R u91 Z544 91)⟩,⟨(R Z1198 u85 85),Z4496,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R Z5251 u48 48),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,⟨Z2800,Z6820,Z2800,Z2800⟩⟩,⟨⟨Z721,Z4068,Z7537,Z721⟩,⟨(R u27 Z1400 27),(R Z4634 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2255 108),Z5454,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z6943,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z7101 u21 21) u85 85),(R u65 Z24 65)⟩,⟨Z896,(R Z4238 u56 56),Z896,Z896⟩,⟨(R u27 Z1559 27),Z5010,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2431,(R Z5704 u56 56),Z2431,Z2431⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3564,(R (R (R (R Z7225 u10 10) u21 21) u74 74) u85 85),(R (R Z270 u8 8) u38 38)⟩,⟨Z1095,Z4388,Z1095,Z1095⟩,⟨Z1815,Z5135,Z1815,Z1815⟩,⟨(R u116 Z2683 116),(R (R Z6731 u10 10) u74 74),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z596,Z3787,(R (R Z7414 u21 21) u85 85),Z596⟩,⟨Z1231,Z4530,Z1231,Z1231⟩,⟨(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),Z5298,(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2034 u8 8) u38 38) 40) u56 56)⟩,⟨Z2838,Z6854,Z2838,Z2838⟩⟩,⟨⟨Z747,(R Z4106 u56 56),(R (R Z7582 u21 21) u85 85),Z747⟩,⟨Z1450,(R Z4662 u48 48),Z1450,Z1450⟩,⟨(R u108 Z2271 108),(R Z5491 u48 48),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3132 121),(R (R Z6966 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3386,Z7132,(R u1 Z42 1)⟩,⟨Z932,Z4278,Z932,Z932⟩,⟨(R u91 Z1597 91),(R Z5066 u48 48),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2548,(R Z5749 u56 56),Z2548,Z2548⟩⟩,⟨⟨(R u72 Z380 72),Z3602,(R (R Z7254 u10 10) u74 74),(R u72 Z380 72)⟩,⟨Z1136,Z4426,Z1136,Z1136⟩,⟨(R u116 (R u108 Z1864 108) 116),(R (R Z5174 u48 48) u56 56),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u116 Z2699 116),(R (R Z6754 u10 10) u74 74),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z665,Z3835,Z7456,Z665⟩,⟨(R u72 Z1247 72),(R Z4564 u48 48),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2122,Z5357,Z2122,Z2122⟩,⟨(R u116 Z2892 116),Z6898,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z768,Z4138,(R (R Z7624 u21 21) u85 85),Z768⟩,⟨Z1503,(R Z4694 u56 56),Z1503,Z1503⟩,⟨(R u101 Z2311 101),(R Z5538 u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u64 Z3174 64),Z6996,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3460,(R (R Z7177 u10 10) u74 74),(R u65 Z116 65)⟩,⟨(R u91 Z980 91),Z4312,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1644,Z5090,Z1644,Z1644⟩,⟨(R u116 Z2578 116),(R Z5812 u56 56),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z406,Z3690,(R (R Z7307 u21 21) u85 85),Z406⟩,⟨Z1158,Z4462,Z1158,Z1158⟩,⟨(R u101 Z1899 101),Z5203,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2771,Z6794,Z2771,Z2771⟩⟩,⟨⟨(R Z694 u10 10),Z3880,Z7506,(R Z694 u10 10)⟩,⟨(R u27 Z1365 27),(R Z4596 u48 48),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2193 u44 44) u59 59),Z5403,(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z2947 57),(R (R Z6919 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4170,Z7676,(R (R Z802 u8 8) u48 48)⟩,⟨Z1519,Z4726,Z1519,Z1519⟩,⟨Z2358,(R Z5591 u48 48),Z2358,Z2358⟩,⟨(R u64 Z3214 64),(R (R Z7041 u10 10) u74 74),(R u64 Z3214 64),(R u64 Z3214 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u64 (R Z3287 u48 48) 64),Z7083,(R u1 Z7 1)⟩,⟨(R u72 Z823 72),Z4210,Z7782,(R u72 Z823 72)⟩,⟨Z1544,Z4979,Z1544,Z1544⟩,⟨Z2411,Z5667,Z2411,Z2411⟩⟩,⟨⟨(R u72 Z186 72),Z3528,(R (R Z7206 u10 10) u74 74),(R u72 Z186 72)⟩,⟨(R u116 Z1025 116),Z4360,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1760,(R Z5120 u48 48),Z1760,Z1760⟩,⟨(R u116 Z2627 116),(R Z5870 u56 56),(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u91 Z557 91),Z3749,Z7364,(R u91 Z557 91)⟩,⟨Z1202,Z4504,Z1202,Z1202⟩,⟨(R u37 Z1972 37),Z5256,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2804,Z6829,Z2804,Z2804⟩⟩,⟨⟨Z726,Z4078,Z7558,Z726⟩,⟨(R u27 Z1404 27),Z4642,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2259 108),(R Z5466 u48 48),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,Z6948,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,Z7108,(R u65 Z28 65)⟩,⟨Z906,Z4248,Z906,Z906⟩,⟨(R u27 Z1566 27),(R (R Z5038 u48 48) u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u108 Z2462 108),(R Z5713 u56 56),(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u72 Z287 72),Z3570,(R (R Z7232 u10 10) u74 74),(R u72 Z287 72)⟩,⟨Z1109,Z4398,Z1109,Z1109⟩,⟨Z1822,(R Z5141 u48 48),Z1822,Z1822⟩,⟨(R u116 Z2687 116),Z6736,(R u116 Z2687 116),(R u116 Z2687 116)⟩⟩,⟨⟨(R u108 Z609 108),Z3810,(R (R Z7421 u21 21) u85 85),(R u108 Z609 108)⟩,⟨(R u72 Z1235 72),(R Z4538 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u57 Z2067 57),Z5318,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2843,Z6876,Z2843,Z2843⟩⟩,⟨⟨Z753,Z4114,(R (R Z7588 u21 21) u85 85),Z753⟩,⟨(R Z1470 u25 25),(R Z4670 u48 48),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R u108 Z2275 108),Z5497,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3142 121),Z6973,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3403,Z7140,(R u65 Z65 65)⟩,⟨Z936,(R Z4288 u48 48),Z936,Z936⟩,⟨(R u64 Z1616 64),Z5074,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2560,(R Z5772 u48 48),Z2560,Z2560⟩⟩,⟨⟨(R u72 Z385 72),Z3616,(R (R Z7262 u10 10) u74 74),(R u72 Z385 72)⟩,⟨Z1140,Z4434,Z1140,Z1140⟩,⟨(R u37 Z1885 37),Z5178,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2708 37),(R (R Z6761 u10 10) u74 74),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z670,Z3854,Z7481,Z670⟩,⟨(R (R Z1328 u10 10) u25 25),Z4572,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z5366 u48 48),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2916 57),(R (R Z6903 u10 10) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z773,Z4146,Z7640,Z773⟩,⟨Z1507,Z4702,Z1507,Z1507⟩,⟨(R u101 Z2320 101),Z5557,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3193,Z7004,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3469,(R (R Z7183 u10 10) u74 74),(R u65 Z126 65)⟩,⟨Z992,Z4320,Z992,Z992⟩,⟨(R Z1656 u128 128),Z5099,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u116 Z2582 116),Z5829,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3696,(R (R Z7320 u21 21) u85 85),(R u65 Z443 65)⟩,⟨(R Z1170 u21 21),Z4470,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1904 101),Z5213,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2778 u38 38),Z6800,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z700,Z3884,Z7512,Z700⟩,⟨(R u91 Z1380 91),(R Z4606 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2198 108),Z5415,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 Z2951 57),Z6923,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z807,Z4178,Z7688,Z807⟩,⟨Z1528,Z4904,Z1528,Z1528⟩,⟨Z2371,Z5595,Z2371,Z2371⟩,⟨(R u64 Z3221 64),(R (R Z7047 u10 10) u74 74),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3317,Z7089,(R u1 Z11 1)⟩,⟨(R u65 Z859 65),Z4220,Z7789,(R u65 Z859 65)⟩,⟨Z1548,Z4986,Z1548,Z1548⟩,⟨Z2418,(R (R Z5689 u48 48) u56 56),Z2418,Z2418⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3540,(R (R Z7213 u10 10) u74 74),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1029,Z4368,Z1029,Z1029⟩,⟨Z1765,Z5124,Z1765,Z1765⟩,⟨(R u116 Z2674 116),Z6717,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z570,Z3757,Z7390,Z570⟩,⟨(R Z1222 u8 8),Z4514,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1996 101),Z5276,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2821,Z6839,Z2821,Z2821⟩⟩,⟨⟨Z732,Z4086,(R (R Z7568 u21 21) u85 85),Z732⟩,⟨(R u91 Z1424 91),(R Z4650 u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2263 108),Z5473,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u116 Z3093 116),Z6954,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3373,Z7115,(R u65 Z32 65)⟩,⟨Z918,Z4258,Z918,Z918⟩,⟨(R u91 Z1580 91),Z5048,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2485 u104 104) u128 128),Z5730,(R (R Z2485 u104 104) u128 128),(R (R Z2485 u104 104) u128 128)⟩⟩,⟨⟨(R Z321 u8 8),Z3577,(R (R Z7238 u10 10) u74 74),(R Z321 u8 8)⟩,⟨Z1113,(R Z4406 u56 56),Z1113,Z1113⟩,⟨(R u116 Z1847 116),(R Z5153 u56 56),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2691 116),Z6743,(R u116 Z2691 116),(R u116 Z2691 116)⟩⟩,⟨⟨Z618,Z3816,Z7429,Z618⟩,⟨(R u72 Z1239 72),Z4546,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u57 Z2080 57),Z5326,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2853,Z6887,Z2853,Z2853⟩⟩,⟨⟨Z758,Z4122,(R (R Z7595 u21 21) u85 85),Z758⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z4678 u56 56),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u37 Z2284 37),(R Z5505 u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3150 121),Z6980,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨Z88,Z3434,Z7160,Z88⟩,⟨(R u27 Z954 27),Z4296,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u64 Z1624 64),(R Z5081 u48 48),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R Z2565 u52 52),(R Z5784 u56 56),(R Z2565 u52 52),(R Z2565 u52 52)⟩⟩,⟨⟨(R u72 Z393 72),Z3635,(R (R Z7281 u10 10) u74 74),(R u72 Z393 72)⟩,⟨(R Z1144 u85 85),(R Z4442 u48 48),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z1891 101),Z5185,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2732 101),(R (R Z6766 u21 21) u85 85),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z675,Z3861,(R (R Z7492 u21 21) u85 85),Z675⟩,⟨Z1344,Z4578,Z1344,Z1344⟩,⟨(R u108 Z2154 108),Z5387,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R Z6907 u10 10) u74 74),(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨Z777,Z4154,Z7649,Z777⟩,⟨Z1511,(R Z4710 u56 56),Z1511,Z1511⟩,⟨Z2335,Z5572,Z2335,Z2335⟩,⟨Z3203,Z7025,Z3203,Z3203⟩⟩⟩,⟨⟨⟨Z141,Z3475,(R (R Z7190 u10 10) u74 74),Z141⟩,⟨Z1003,Z4329,Z1003,Z1003⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5103,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2586,(R (R Z5843 u48 48) u56 56),Z2586,Z2586⟩⟩,⟨⟨Z512,Z3712,(R (R Z7327 u21 21) u85 85),Z512⟩,⟨Z1182,Z4478,Z1182,Z1182⟩,⟨(R u101 Z1939 101),Z5220,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2788,(R (R Z6807 u21 21) u85 85),Z2788,Z2788⟩⟩,⟨⟨Z707,(R Z3959 u56 56),Z7522,Z707⟩,⟨(R u91 Z1390 91),Z4614,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2205 108),(R Z5439 u56 56),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2955 57),Z6932,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u72 Z811 72),Z4186,Z7700,(R u72 Z811 72)⟩,⟨Z1532,Z4909,Z1532,Z1532⟩,⟨Z2378,Z5606,Z2378,Z2378⟩,⟨Z3252,Z7054,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,(R (R Z7095 u21 21) u85 85),(R u65 Z20 65)⟩,⟨Z884,Z4230,Z7840,Z884⟩,⟨Z1552,(R Z4995 u48 48),Z1552,Z1552⟩,⟨Z2427,Z5696,Z2427,Z2427⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3546,(R (R (R (R Z7218 u10 10) u21 21) u74 74) u85 85),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 Z1033 116),Z4378,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1799,(R Z5131 u48 48),Z1799,Z1799⟩,⟨(R u116 Z2679 116),Z6722,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3780,Z7406,(R (R Z588 u10 10) u44 44)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4522,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2000 101),(R Z5293 u48 48),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R Z2830 u56 56),Z6846,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z738,(R Z4096 u48 48),(R (R Z7575 u21 21) u85 85),Z738⟩,⟨(R u91 Z1428 91),(R (R Z4657 u48 48) u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2267 108),Z5480,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3111 57),(R (R Z6960 u21 21) u85 85),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3380,Z7122,(R u1 Z36 1)⟩,⟨Z927,Z4270,Z927,Z927⟩,⟨(R u91 Z1590 91),Z5059,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2529 121),(R Z5737 u48 48),(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z331 72),Z3591,(R (R Z7246 u10 10) u74 74),(R u72 Z331 72)⟩,⟨Z1132,Z4414,Z1132,Z1132⟩,⟨(R u116 Z1854 116),Z5163,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u116 Z2695 116),(R (R Z6750 u10 10) u74 74),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z640,Z3823,Z7438,Z640⟩,⟨(R u72 Z1243 72),Z4556,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u121 Z2102 121),Z5337,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2857,Z6891,Z2857,Z2857⟩⟩,⟨⟨Z763,Z4130,(R (R Z7603 u21 21) u85 85),Z763⟩,⟨(R (R Z1499 u85 85) u89 89),Z4686,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R u37 Z2291 37),Z5516,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u64 Z3161 64),Z6989,(R u64 Z3161 64),(R u64 Z3161 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3441,(R (R Z7173 u10 10) u74 74),(R u1 Z99 1)⟩,⟨(R u91 Z971 91),Z4304,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,Z5085,Z1634,Z1634⟩,⟨(R u116 Z2571 116),(R Z5796 u48 48),(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3645,(R (R Z7294 u21 21) u85 85),(R (R u72 Z402 72) u104 104)⟩,⟨Z1148,Z4452,Z1148,Z1148⟩,⟨(R u101 Z1895 101),Z5190,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2748 u85 85),Z6781,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨Z685,Z3866,(R (R Z7499 u21 21) u85 85),Z685⟩,⟨(R Z1355 u89 89),Z4586,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2168 u74 74),(R (R Z5399 u48 48) u56 56),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2939 121),(R (R Z6914 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z789,(R Z4162 u48 48),Z7657,Z789⟩,⟨Z1515,(R Z4718 u56 56),Z1515,Z1515⟩,⟨(R (R Z2351 u38 38) u48 48),(R Z5583 u56 56),(R (R Z2351 u38 38) u48 48),(R (R Z2351 u38 38) u48 48)⟩,⟨(R Z3207 u128 128),(R (R Z7037 u10 10) u74 74),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3495,(R (R Z7196 u10 10) u74 74),(R Z164 u8 8)⟩,⟨(R Z1013 u52 52),(R Z4341 u48 48),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5110,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2606,(R (R Z5848 u48 48) u56 56),Z2606,Z2606⟩⟩,⟨⟨(R u27 Z524 27),Z3718,Z7334,(R u27 Z524 27)⟩,⟨Z1194,(R Z4488 u48 48),Z1194,Z1194⟩,⟨Z1958,(R Z5240 u48 48),Z1958,Z1958⟩,⟨Z2795,(R (R Z6813 u21 21) u85 85),Z2795,Z2795⟩⟩,⟨⟨Z717,Z4058,Z7529,Z717⟩,⟨(R u27 Z1396 27),(R Z4622 u48 48),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2251 108),(R Z5450 u56 56),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2975 121),Z6936,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z815,Z4194,Z7736,Z815⟩,⟨Z1536,Z4916,Z1536,Z1536⟩,⟨Z2382,(R (R Z5634 u48 48) u56 56),Z2382,Z2382⟩,⟨(R (R Z3260 u123 123) u128 128),Z7063,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3271 64),Z7073,(R u1 Z4 1)⟩,⟨(R u72 Z820 72),Z4204,Z7760,(R u72 Z820 72)⟩,⟨Z1541,(R Z4945 u48 48),Z1541,Z1541⟩,⟨(R Z2404 u48 48),(R Z5659 u56 56),(R Z2404 u48 48),(R Z2404 u48 48)⟩⟩,⟨⟨Z181,Z3514,(R (R Z7203 u10 10) u74 74),Z181⟩,⟨(R u116 Z1019 116),(R Z4354 u56 56),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1737 u38 38),Z5115,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2621 116),Z5854,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨(R u91 Z548 91),Z3743,Z7351,(R u91 Z548 91)⟩,⟨Z1199,(R Z4498 u56 56),Z1199,Z1199⟩,⟨(R u37 Z1969 37),Z5252,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2801,Z6823,Z2801,Z2801⟩⟩,⟨⟨(R Z722 u74 74),Z4070,Z7552,(R Z722 u74 74)⟩,⟨(R u27 Z1401 27),(R Z4636 u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2256 108),(R Z5457 u48 48),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),Z6944,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3339,(R (R Z7102 u21 21) u85 85),(R u65 Z25 65)⟩,⟨Z898,(R Z4240 u56 56),Z898,Z898⟩,⟨(R u27 Z1560 27),Z5020,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2432,Z5705,Z2432,Z2432⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3566,(R (R Z7227 u10 10) u74 74),(R (R Z271 u8 8) u38 38)⟩,⟨Z1106,Z4390,Z1106,Z1106⟩,⟨Z1817,Z5136,Z1817,Z1817⟩,⟨(R u116 Z2684 116),Z6733,(R u116 Z2684 116),(R u116 Z2684 116)⟩⟩,⟨⟨(R u108 Z598 108),Z3789,(R (R Z7417 u21 21) u85 85),(R u108 Z598 108)⟩,⟨Z1232,Z4532,Z1232,Z1232⟩,⟨(R (R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48) u56 56),Z5304,(R (R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48) u56 56),(R (R (R u40 (R (R Z2035 u8 8) u38 38) 40) u48 48) u56 56)⟩,⟨Z2839,Z6869,Z2839,Z2839⟩⟩,⟨⟨Z749,(R Z4108 u56 56),(R (R Z7583 u21 21) u85 85),Z749⟩,⟨Z1457,(R Z4664 u48 48),Z1457,Z1457⟩,⟨(R u108 Z2272 108),(R Z5492 u48 48),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3136 121),(R (R Z6968 u21 21) u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3388,Z7134,(R u1 Z45 1)⟩,⟨Z933,Z4280,Z933,Z933⟩,⟨(R u91 Z1598 91),Z5068,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2551,(R Z5764 u56 56),Z2551,Z2551⟩⟩,⟨⟨(R u72 Z381 72),Z3613,(R (R Z7255 u10 10) u74 74),(R u72 Z381 72)⟩,⟨Z1137,Z4428,Z1137,Z1137⟩,⟨(R u37 Z1879 37),(R Z5175 u48 48),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,(R (R Z6755 u10 10) u74 74),Z2700,Z2700⟩⟩,⟨⟨Z666,Z3839,Z7476,Z666⟩,⟨Z1249,Z4566,Z1249,Z1249⟩,⟨Z2134,Z5358,Z2134,Z2134⟩,⟨(R u116 Z2898 116),Z6899,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z770,Z4140,(R (R Z7625 u21 21) u85 85),Z770⟩,⟨Z1504,(R Z4696 u56 56),Z1504,Z1504⟩,⟨(R u101 Z2313 101),Z5549,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3178,Z6998,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3462,(R (R Z7178 u10 10) u74 74),(R u65 Z117 65)⟩,⟨(R u91 Z982 91),Z4314,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1646,Z5091,Z1646,Z1646⟩,⟨(R u116 Z2579 116),Z5814,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3691,Z7310,(R u1 Z417 1)⟩,⟨Z1167,Z4464,Z1167,Z1167⟩,⟨(R u101 Z1901 101),Z5205,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6795,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z695,Z3881,Z7507,Z695⟩,⟨(R u27 Z1374 27),Z4598,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5406,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z2948 57),Z6920,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4172,Z7679,(R (R Z803 u8 8) u48 48)⟩,⟨Z1520,Z4728,Z1520,Z1520⟩,⟨Z2367,Z5592,Z2367,Z2367⟩,⟨(R u64 Z3215 64),(R (R Z7042 u10 10) u74 74),(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 (R (R Z3288 u48 48) u56 56) 64),Z7084,(R u1 Z8 1)⟩,⟨Z826,Z4212,Z7784,Z826⟩,⟨Z1545,Z4983,Z1545,Z1545⟩,⟨Z2414,Z5669,Z2414,Z2414⟩⟩,⟨⟨Z191,Z3530,(R (R Z7209 u10 10) u74 74),Z191⟩,⟨Z1026,Z4362,Z1026,Z1026⟩,⟨Z1761,Z5121,Z1761,Z1761⟩,⟨(R u116 Z2630 116),(R Z5871 u56 56),(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u91 Z558 91),Z3750,Z7365,(R u91 Z558 91)⟩,⟨Z1203,Z4506,Z1203,Z1203⟩,⟨(R u37 Z1973 37),Z5258,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2805,Z6830,Z2805,Z2805⟩⟩,⟨⟨Z728,Z4080,Z7559,Z728⟩,⟨(R u91 Z1421 91),Z4644,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2260 108),(R Z5469 u56 56),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3052,Z6949,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,Z7109,(R u65 Z29 65)⟩,⟨Z908,Z4250,Z908,Z908⟩,⟨(R u27 Z1570 27),(R Z5039 u48 48),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2465,Z5716,Z2465,Z2465⟩⟩,⟨⟨(R u72 Z289 72),Z3572,(R (R Z7233 u10 10) u74 74),(R u72 Z289 72)⟩,⟨Z1110,Z4400,Z1110,Z1110⟩,⟨(R u40 Z1825 40),(R Z5144 u56 56),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u116 Z2688 116),Z6738,(R u116 Z2688 116),(R u116 Z2688 116)⟩⟩,⟨⟨(R u108 Z610 108),Z3811,Z7424,(R u108 Z610 108)⟩,⟨Z1236,(R Z4540 u56 56),Z1236,Z1236⟩,⟨(R u57 Z2070 57),(R Z5320 u48 48),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2847,(R (R Z6884 u10 10) u74 74),Z2847,Z2847⟩⟩,⟨⟨Z754,Z4116,(R (R Z7591 u21 21) u85 85),Z754⟩,⟨Z1476,(R Z4672 u48 48),Z1476,Z1476⟩,⟨Z2276,Z5498,Z2276,Z2276⟩,⟨(R u121 Z3143 121),Z6976,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3410,Z7142,(R u65 Z67 65)⟩,⟨(R u27 Z938 27),Z4290,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1620,Z5075,Z1620,Z1620⟩,⟨Z2561,(R Z5773 u48 48),Z2561,Z2561⟩⟩,⟨⟨(R u72 Z387 72),Z3620,(R (R Z7263 u10 10) u74 74),(R u72 Z387 72)⟩,⟨Z1141,Z4436,Z1141,Z1141⟩,⟨(R (R u37 Z1888 37) u38 38),Z5180,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u37 Z2712 37),(R (R Z6762 u10 10) u74 74),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z671,Z3858,(R (R Z7489 u21 21) u85 85),Z671⟩,⟨(R Z1329 u25 25),(R Z4573 u56 56),(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨(R u108 Z2144 108),Z5381,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2917 57),(R (R (R (R Z6904 u10 10) u21 21) u74 74) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z774,Z4148,Z7643,Z774⟩,⟨Z1508,Z4704,Z1508,Z1508⟩,⟨(R u101 Z2322 101),(R Z5566 u48 48),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3194,Z7006,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3470,(R (R Z7185 u10 10) u74 74),(R u65 Z127 65)⟩,⟨Z995,Z4324,Z995,Z995⟩,⟨(R Z1657 u128 128),Z5100,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2583 116),(R Z5834 u56 56),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3707,(R (R Z7321 u21 21) u85 85),(R u65 Z447 65)⟩,⟨Z1173,Z4472,Z1173,Z1173⟩,⟨(R u101 Z1936 101),(R Z5215 u48 48),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6803,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z701,Z3888,Z7513,Z701⟩,⟨(R u91 Z1381 91),(R Z4608 u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2200 108),(R Z5424 u48 48),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 Z2952 57),Z6926,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u72 Z808 72),Z4180,Z7694,(R u72 Z808 72)⟩,⟨Z1529,Z4905,Z1529,Z1529⟩,⟨Z2374,Z5596,Z2374,Z2374⟩,⟨Z3227,(R (R Z7048 u10 10) u74 74),Z3227,Z3227⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3318,Z7090,(R u1 Z16 1)⟩,⟨(R u65 Z866 65),Z4222,Z7794,(R u65 Z866 65)⟩,⟨Z1549,Z4988,Z1549,Z1549⟩,⟨Z2420,(R Z5690 u48 48),Z2420,Z2420⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3542,(R (R (R (R Z7215 u10 10) u21 21) u74 74) u85 85),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u116 Z1030 116),Z4372,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1773,Z5125,Z1773,Z1773⟩,⟨(R u116 Z2675 116),(R (R Z6718 u21 21) u85 85),(R u116 Z2675 116),(R u116 Z2675 116)⟩⟩,⟨⟨Z582,Z3763,(R (R Z7398 u21 21) u85 85),Z582⟩,⟨(R (R Z1224 u8 8) u56 56),Z4516,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1997 101),(R Z5285 u48 48),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2824,Z6842,Z2824,Z2824⟩⟩,⟨⟨Z733,Z4088,(R (R Z7569 u21 21) u85 85),Z733⟩,⟨(R u91 Z1425 91),(R Z4652 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2264 108),(R Z5474 u48 48),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z6956,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3375,Z7116,(R u65 Z33 65)⟩,⟨Z920,Z4260,Z920,Z920⟩,⟨(R u91 Z1584 91),Z5049,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u57 Z2490 57),(R (R Z5734 u48 48) u56 56),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨(R Z322 u8 8),Z3578,(R (R Z7239 u10 10) u74 74),(R Z322 u8 8)⟩,⟨Z1114,(R Z4408 u56 56),Z1114,Z1114⟩,⟨Z1848,Z5155,Z1848,Z1848⟩,⟨(R u116 Z2692 116),Z6745,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z619,Z3817,Z7432,Z619⟩,⟨Z1240,Z4548,Z1240,Z1240⟩,⟨(R u121 Z2093 121),Z5327,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2854,(R (R Z6888 u21 21) u85 85),Z2854,Z2854⟩⟩,⟨⟨Z759,Z4124,(R (R Z7599 u21 21) u85 85),Z759⟩,⟨(R (R Z1495 u85 85) u89 89),(R Z4680 u56 56),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u37 Z2285 37),Z5506,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3155,Z6982,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3436,Z7161,(R u1 Z89 1)⟩,⟨(R u91 Z964 91),(R Z4298 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u64 Z1625 64),Z5082,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R Z2567 u52 52),(R Z5785 u56 56),(R Z2567 u52 52),(R Z2567 u52 52)⟩⟩,⟨⟨(R u72 Z396 72),Z3639,(R (R Z7284 u10 10) u74 74),(R u72 Z396 72)⟩,⟨(R Z1145 u85 85),(R Z4444 u48 48),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1892 101),(R Z5187 u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2734 101),Z6767,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z679,Z3862,(R (R Z7495 u21 21) u85 85),Z679⟩,⟨Z1348,Z4580,Z1348,Z1348⟩,⟨(R u108 Z2155 108),Z5394,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2931 121),(R (R Z6908 u10 10) u74 74),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z778,Z4156,Z7650,Z778⟩,⟨Z1512,(R Z4712 u56 56),Z1512,Z1512⟩,⟨Z2336,Z5575,Z2336,Z2336⟩,⟨Z3204,Z7028,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z161,Z3477,(R (R Z7191 u10 10) u74 74),Z161⟩,⟨Z1006,Z4330,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5107,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2587,(R Z5844 u48 48),Z2587,Z2587⟩⟩,⟨⟨(R u27 Z515 27),Z3713,(R (R Z7329 u21 21) u85 85),(R u27 Z515 27)⟩,⟨Z1183,Z4480,Z1183,Z1183⟩,⟨(R u101 Z1940 101),Z5221,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2790,(R (R Z6808 u21 21) u85 85),Z2790,Z2790⟩⟩,⟨⟨Z711,Z4050,Z7525,Z711⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z4616,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2209,Z5441,Z2209,Z2209⟩,⟨(R u57 Z2956 57),(R (R Z6933 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u72 Z812 72),Z4188,Z7702,(R u72 Z812 72)⟩,⟨Z1533,Z4913,Z1533,Z1533⟩,⟨Z2379,(R Z5610 u48 48),Z2379,Z2379⟩,⟨Z3257,(R (R Z7055 u21 21) u85 85),Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3331,(R (R Z7096 u21 21) u85 85),(R u65 Z21 65)⟩,⟨Z887,Z4232,Z7846,Z887⟩,⟨Z1553,Z4996,Z1553,Z1553⟩,⟨Z2428,Z5699,Z2428,Z2428⟩⟩,⟨⟨Z247,Z3550,(R (R (R (R Z7221 u10 10) u21 21) u74 74) u85 85),Z247⟩,⟨(R u116 Z1034 116),Z4380,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1812,Z5132,Z1812,Z1812⟩,⟨(R u116 Z2680 116),Z6725,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3783,Z7409,(R (R Z589 u10 10) u44 44)⟩,⟨Z1228,Z4524,Z1228,Z1228⟩,⟨(R Z2009 u104 104),(R (R Z5294 u48 48) u56 56),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R Z2831 u56 56),Z6850,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z739,Z4098,(R (R Z7576 u21 21) u85 85),Z739⟩,⟨(R u91 Z1429 91),(R (R Z4658 u48 48) u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2268 108),(R Z5481 u48 48),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3112 57),(R (R Z6961 u21 21) u85 85),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3382,Z7126,(R u1 Z38 1)⟩,⟨Z929,Z4272,Z929,Z929⟩,⟨(R u91 Z1591 91),Z5060,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2537,(R Z5739 u56 56),Z2537,Z2537⟩⟩,⟨⟨(R u72 Z334 72),Z3593,(R (R Z7248 u10 10) u74 74),(R u72 Z334 72)⟩,⟨Z1133,Z4416,Z1133,Z1133⟩,⟨(R u116 (R u108 Z1858 108) 116),(R Z5165 u48 48),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u116 Z2696 116),(R (R (R (R Z6751 u10 10) u21 21) u74 74) u85 85),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z642,Z3824,Z7442,Z642⟩,⟨(R u72 Z1244 72),Z4558,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u121 Z2106 121),Z5340,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2858,Z6892,Z2858,Z2858⟩⟩,⟨⟨Z764,Z4132,(R (R Z7618 u21 21) u85 85),Z764⟩,⟨Z1500,Z4688,Z1500,Z1500⟩,⟨(R u101 Z2304 101),Z5526,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u64 Z3170 64),Z6990,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3443,(R (R Z7174 u10 10) u74 74),(R u1 Z100 1)⟩,⟨(R u91 Z973 91),Z4306,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1635,Z5086,Z1635,Z1635⟩,⟨Z2573,(R (R Z5798 u48 48) u56 56),Z2573,Z2573⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3661,Z7295,(R (R u72 Z403 72) u104 104)⟩,⟨Z1154,(R Z4454 u56 56),Z1154,Z1154⟩,⟨(R u101 Z1896 101),Z5192,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2753,Z6784,Z2753,Z2753⟩⟩,⟨⟨Z686,Z3868,Z7501,Z686⟩,⟨(R (R Z1356 u74 74) u89 89),Z4588,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2170,(R Z5400 u48 48),Z2170,Z2170⟩,⟨(R u121 Z2940 121),(R (R Z6915 u10 10) u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z798 u8 8),(R Z4164 u48 48),Z7658,(R Z798 u8 8)⟩,⟨Z1516,(R Z4720 u56 56),Z1516,Z1516⟩,⟨(R (R Z2353 u38 38) u48 48),Z5584,(R (R Z2353 u38 38) u48 48),(R (R Z2353 u38 38) u48 48)⟩,⟨(R Z3208 u128 128),(R (R Z7038 u10 10) u74 74),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3508,(R (R Z7197 u10 10) u74 74),(R u72 Z172 72)⟩,⟨(R Z1014 u52 52),(R Z4342 u48 48),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1712,(R Z5111 u56 56),Z1712,Z1712⟩,⟨(R (R Z2615 u52 52) u59 59),(R (R Z5849 u48 48) u56 56),(R (R Z2615 u52 52) u59 59),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨(R u27 Z528 27),Z3719,Z7337,(R u27 Z528 27)⟩,⟨(R Z1195 u85 85),Z4490,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5242,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨Z2796,(R (R Z6815 u21 21) u85 85),Z2796,Z2796⟩⟩,⟨⟨(R Z718 u74 74),Z4060,Z7533,(R Z718 u74 74)⟩,⟨(R u27 Z1397 27),(R Z4624 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2252 108),Z5451,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2976 121),Z6937,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z816,Z4196,Z7738,Z816⟩,⟨Z1537,Z4918,Z1537,Z1537⟩,⟨Z2395,(R Z5636 u48 48),Z2395,Z2395⟩,⟨(R (R Z3262 u123 123) u128 128),Z7068,(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3277 64),Z7080,(R u1 Z5 1)⟩,⟨(R u72 Z821 72),Z4206,Z7761,(R u72 Z821 72)⟩,⟨Z1542,Z4947,Z1542,Z1542⟩,⟨(R Z2406 u48 48),Z5661,(R Z2406 u48 48),(R Z2406 u48 48)⟩⟩,⟨⟨(R u72 Z184 72),Z3515,(R (R Z7204 u10 10) u74 74),(R u72 Z184 72)⟩,⟨Z1021,(R Z4356 u56 56),Z1021,Z1021⟩,⟨Z1755,Z5116,Z1755,Z1755⟩,⟨(R u116 Z2623 116),Z5860,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u91 Z550 91),Z3746,Z7353,(R u91 Z550 91)⟩,⟨(R Z1200 u85 85),(R Z4500 u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z1970 37),Z5253,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2802,Z6824,Z2802,Z2802⟩⟩,⟨⟨(R Z723 u74 74),Z4074,Z7554,(R Z723 u74 74)⟩,⟨(R u27 Z1402 27),Z4638,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2257 108),(R Z5460 u56 56),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),(R (R Z6946 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3341,(R (R Z7104 u21 21) u85 85),(R u65 Z26 65)⟩,⟨Z901,Z4244,Z901,Z901⟩,⟨(R u27 Z1564 27),(R Z5029 u48 48),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2433,Z5708,Z2433,Z2433⟩⟩,⟨⟨(R Z272 u38 38),Z3568,(R (R Z7228 u10 10) u74 74),(R Z272 u38 38)⟩,⟨Z1107,(R Z4394 u48 48),Z1107,Z1107⟩,⟨Z1818,Z5137,Z1818,Z1818⟩,⟨(R u116 Z2685 116),Z6734,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨(R u108 Z600 108),Z3791,(R (R Z7418 u21 21) u85 85),(R u108 Z600 108)⟩,⟨(R u72 Z1233 72),Z4534,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R (R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48) u56 56),Z5305,(R (R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48) u56 56),(R (R (R u40 (R (R Z2037 u8 8) u38 38) 40) u48 48) u56 56)⟩,⟨Z2840,Z6871,Z2840,Z2840⟩⟩,⟨⟨Z751,Z4110,(R (R Z7585 u21 21) u85 85),Z751⟩,⟨(R (R Z1468 u21 21) u25 25),(R Z4666 u48 48),(R (R Z1468 u21 21) u25 25),(R (R Z1468 u21 21) u25 25)⟩,⟨(R u108 Z2273 108),(R Z5493 u48 48),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3137 121),(R (R Z6969 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3390,Z7135,(R u65 Z62 65)⟩,⟨Z934,Z4282,Z934,Z934⟩,⟨Z1603,Z5070,Z1603,Z1603⟩,⟨Z2558,(R Z5769 u48 48),Z2558,Z2558⟩⟩,⟨⟨(R u72 Z382 72),Z3614,(R (R Z7259 u10 10) u74 74),(R u72 Z382 72)⟩,⟨Z1138,Z4430,Z1138,Z1138⟩,⟨(R u37 Z1880 37),(R Z5176 u48 48),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),(R (R Z6758 u10 10) u74 74),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z668,Z3840,Z7477,Z668⟩,⟨Z1307,Z4568,Z1307,Z1307⟩,⟨(R Z2138 u44 44),(R Z5359 u56 56),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R (R Z2909 u104 104) u128 128),(R (R Z6901 u10 10) u74 74),(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z771,Z4142,(R (R Z7630 u21 21) u85 85),Z771⟩,⟨Z1505,Z4698,Z1505,Z1505⟩,⟨(R u101 Z2316 101),Z5550,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3183,Z6999,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3463,(R (R Z7179 u10 10) u74 74),(R u65 Z118 65)⟩,⟨Z985,Z4316,Z985,Z985⟩,⟨(R Z1654 u128 128),(R Z5095 u48 48),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u116 Z2580 116),(R (R Z5819 u48 48) u56 56),(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨(R u1 Z424 1),Z3692,Z7311,(R u1 Z424 1)⟩,⟨Z1168,Z4466,Z1168,Z1168⟩,⟨(R u101 Z1902 101),Z5206,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6796,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R Z697 u10 10),Z3882,Z7509,(R Z697 u10 10)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z4600,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2195 u44 44) u59 59),(R Z5413 u56 56),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z2949 57),Z6921,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u72 Z805 72),(R Z4174 u56 56),Z7680,(R u72 Z805 72)⟩,⟨Z1526,Z4730,Z1526,Z1526⟩,⟨Z2368,Z5593,Z2368,Z2368⟩,⟨(R u64 Z3219 64),(R (R Z7043 u10 10) u74 74),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u64 (R (R Z3289 u48 48) u56 56) 64),Z7085,(R u1 Z9 1)⟩,⟨Z830,Z4214,Z7785,Z830⟩,⟨Z1546,(R Z4984 u48 48),Z1546,Z1546⟩,⟨Z2415,Z5671,Z2415,Z2415⟩⟩,⟨⟨Z194,Z3538,(R (R Z7210 u10 10) u74 74),Z194⟩,⟨Z1027,Z4364,Z1027,Z1027⟩,⟨Z1762,Z5122,Z1762,Z1762⟩,⟨Z2639,Z6713,Z2639,Z2639⟩⟩,⟨⟨Z560,Z3754,Z7367,Z560⟩,⟨Z1206,Z4508,Z1206,Z1206⟩,⟨(R u37 Z1974 37),(R Z5264 u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2806,Z6833,Z2806,Z2806⟩⟩,⟨⟨Z729,Z4082,Z7564,Z729⟩,⟨(R u91 Z1422 91),Z4646,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2261 108),Z5471,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R (R (R Z3076 u44 44) u52 52) u59 59),Z6950,(R (R (R Z3076 u44 44) u52 52) u59 59),(R (R (R Z3076 u44 44) u52 52) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3359,Z7112,(R u65 Z30 65)⟩,⟨Z909,Z4252,Z909,Z909⟩,⟨(R u27 Z1571 27),(R Z5040 u48 48),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2468 108),(R Z5721 u56 56),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨Z298,Z3574,(R (R Z7235 u10 10) u74 74),Z298⟩,⟨Z1111,Z4402,Z1111,Z1111⟩,⟨(R u40 Z1831 40),Z5146,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u116 Z2689 116),Z6739,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨(R u108 Z611 108),Z3813,Z7425,(R u108 Z611 108)⟩,⟨(R u72 Z1237 72),Z4542,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u57 Z2074 57),(R Z5323 u56 56),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨Z2850,Z6885,Z2850,Z2850⟩⟩,⟨⟨Z755,Z4118,(R (R Z7592 u21 21) u85 85),Z755⟩,⟨Z1477,Z4674,Z1477,Z1477⟩,⟨(R u37 Z2278 37),(R Z5503 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3144 121),Z6977,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3432,Z7143,(R u65 Z68 65)⟩,⟨(R u27 Z941 27),Z4292,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u64 Z1621 64),Z5076,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2562 u52 52),Z5778,(R Z2562 u52 52),(R Z2562 u52 52)⟩⟩,⟨⟨(R u72 Z390 72),Z3632,(R (R Z7278 u10 10) u74 74),(R u72 Z390 72)⟩,⟨(R Z1142 u85 85),Z4438,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z1889 101),Z5181,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2714 37),Z6764,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z673,Z3859,(R (R Z7490 u21 21) u85 85),Z673⟩,⟨(R (R Z1330 u10 10) u25 25),(R Z4574 u56 56),(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R u108 Z2145 108),(R Z5383 u48 48),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2923 57),(R (R Z6905 u10 10) u74 74),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z775,Z4150,Z7646,Z775⟩,⟨Z1509,Z4706,Z1509,Z1509⟩,⟨Z2325,(R (R Z5568 u48 48) u56 56),Z2325,Z2325⟩,⟨Z3201,Z7007,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3472,(R (R Z7188 u10 10) u74 74),(R u65 Z129 65)⟩,⟨Z1000,Z4326,Z1000,Z1000⟩,⟨(R Z1658 u128 128),Z5101,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2584,(R Z5840 u48 48),Z2584,Z2584⟩⟩,⟨⟨(R u65 Z450 65),Z3708,(R (R Z7322 u21 21) u85 85),(R u65 Z450 65)⟩,⟨(R Z1174 u21 21),Z4474,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u101 Z1937 101),(R Z5218 u56 56),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2781,Z6804,Z2781,Z2781⟩⟩,⟨⟨Z705,Z3890,Z7519,Z705⟩,⟨(R u91 Z1387 91),Z4610,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2201 108),Z5431,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 Z2953 57),Z6927,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z809,Z4182,Z7695,Z809⟩,⟨Z1530,Z4907,Z1530,Z1530⟩,⟨Z2376,(R Z5601 u48 48),Z2376,Z2376⟩,⟨(R Z3237 u59 59),(R (R Z7050 u10 10) u74 74),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,Z7092,(R u1 Z18 1)⟩,⟨(R (R Z878 u85 85) u89 89),(R Z4226 u48 48),Z7834,(R (R Z878 u85 85) u89 89)⟩,⟨Z1550,Z4989,Z1550,Z1550⟩,⟨Z2424,Z5693,Z2424,Z2424⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3543,(R (R (R (R Z7216 u10 10) u21 21) u74 74) u85 85),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u116 Z1031 116),Z4374,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1787,Z5127,Z1787,Z1787⟩,⟨(R u116 Z2677 116),Z6720,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨(R Z586 u10 10),Z3775,Z7399,(R Z586 u10 10)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4518,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1998 101),Z5290,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2827 u56 56),Z6843,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z734,Z4090,(R (R Z7572 u21 21) u85 85),Z734⟩,⟨(R u91 Z1426 91),(R Z4654 u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2265 108),Z5478,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨Z3105,Z6957,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3376,Z7118,(R u65 Z34 65)⟩,⟨Z923,Z4264,Z923,Z923⟩,⟨(R u91 Z1585 91),(R Z5053 u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u57 Z2499 57),(R Z5735 u48 48),(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R Z323 u8 8),Z3579,(R (R Z7242 u10 10) u74 74),(R Z323 u8 8)⟩,⟨Z1115,Z4410,Z1115,Z1115⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5156,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u116 Z2693 116),(R (R Z6748 u10 10) u74 74),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z621,Z3818,Z7434,Z621⟩,⟨(R u72 Z1241 72),Z4550,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u121 Z2096 121),Z5328,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2855,Z6889,Z2855,Z2855⟩⟩,⟨⟨Z760,Z4126,(R (R Z7600 u21 21) u85 85),Z760⟩,⟨(R Z1496 u89 89),Z4682,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u37 Z2287 37),Z5507,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3158,Z6983,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3437,Z7164,(R u1 Z91 1)⟩,⟨(R u91 Z967 91),(R Z4300 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u64 Z1626 64),Z5083,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u116 Z2568 116),Z5786,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R u72 Z400 72),Z3641,(R (R Z7285 u10 10) u74 74),(R u72 Z400 72)⟩,⟨(R Z1146 u85 85),Z4446,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1893 101),(R Z5188 u56 56),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u101 Z2738 101),Z6770,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z680,Z3863,(R (R Z7496 u21 21) u85 85),Z680⟩,⟨Z1351,Z4582,Z1351,Z1351⟩,⟨(R u108 Z2157 108),(R Z5397 u48 48),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2932 121),(R (R Z6911 u10 10) u74 74),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z780,Z4158,Z7654,Z780⟩,⟨Z1513,(R Z4714 u56 56),Z1513,Z1513⟩,⟨Z2348,Z5578,Z2348,Z2348⟩,⟨(R Z3205 u128 128),Z7029,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3489,(R (R Z7192 u10 10) u74 74),(R Z162 u8 8)⟩,⟨(R Z1011 u52 52),Z4332,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5108 u48 48),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2592,(R Z5845 u48 48),Z2592,Z2592⟩⟩,⟨⟨(R u27 Z518 27),Z3715,(R (R Z7330 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1184,Z4482,Z1184,Z1184⟩,⟨(R u101 Z1941 101),Z5227,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2792,(R (R Z6809 u21 21) u85 85),Z2792,Z2792⟩⟩,⟨⟨Z712,Z4052,Z7526,Z712⟩,⟨Z1394,Z4618,Z1394,Z1394⟩,⟨(R Z2222 u123 123),Z5443,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z2973 121),Z6934,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z813,Z4190,Z7721,Z813⟩,⟨Z1534,(R Z4914 u48 48),Z1534,Z1534⟩,⟨Z2380,(R Z5613 u56 56),Z2380,Z2380⟩,⟨(R (R Z3258 u123 123) u128 128),Z7057,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R (R Z7097 u21 21) u85 85),(R u65 Z22 65)⟩,⟨Z890,Z4234,Z890,Z890⟩,⟨(R u27 Z1554 27),Z4999,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,Z5700,Z2429,Z2429⟩⟩,⟨⟨Z264,Z3551,(R (R (R (R Z7222 u10 10) u21 21) u74 74) u85 85),Z264⟩,⟨(R u116 Z1035 116),Z4382,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1813,Z5133,Z1813,Z1813⟩,⟨(R u116 Z2681 116),Z6726,(R u116 Z2681 116),(R u116 Z2681 116)⟩⟩,⟨⟨(R Z590 u44 44),Z3784,(R (R Z7411 u21 21) u85 85),(R Z590 u44 44)⟩,⟨Z1229,(R Z4526 u48 48),Z1229,Z1229⟩,⟨(R (R (R u40 (R Z2032 u38 38) 40) u48 48) u56 56),(R Z5295 u48 48),(R (R (R u40 (R Z2032 u38 38) 40) u48 48) u56 56),(R (R (R u40 (R Z2032 u38 38) 40) u48 48) u56 56)⟩,⟨Z2834,Z6851,Z2834,Z2834⟩⟩,⟨⟨Z742,Z4100,(R (R Z7578 u21 21) u85 85),Z742⟩,⟨Z1446,(R (R Z4659 u48 48) u56 56),Z1446,Z1446⟩,⟨(R u108 Z2269 108),Z5485,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3118 57),(R (R Z6962 u21 21) u85 85),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3384,Z7128,(R u1 Z39 1)⟩,⟨Z930,Z4274,Z930,Z930⟩,⟨(R u91 Z1592 91),Z5061,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2541,(R Z5747 u56 56),Z2541,Z2541⟩⟩,⟨⟨(R u72 Z335 72),Z3594,(R (R Z7251 u10 10) u74 74),(R u72 Z335 72)⟩,⟨Z1134,Z4420,Z1134,Z1134⟩,⟨(R u108 Z1859 108),(R Z5172 u48 48),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u116 Z2697 116),(R (R Z6752 u10 10) u74 74),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z647,Z3825,Z7448,Z647⟩,⟨Z1245,Z4560,Z1245,Z1245⟩,⟨Z2112,Z5341,Z2112,Z2112⟩,⟨(R u116 Z2886 116),Z6895,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z765,Z4134,(R (R Z7620 u21 21) u85 85),Z765⟩,⟨Z1501,Z4690,Z1501,Z1501⟩,⟨(R u101 Z2307 101),Z5529,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u64 Z3172 64),Z6992,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3452,(R (R (R (R Z7175 u10 10) u21 21) u74 74) u85 85),(R u1 Z101 1)⟩,⟨(R u91 Z977 91),Z4308,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1640,Z5087,Z1640,Z1640⟩,⟨Z2574,(R Z5800 u48 48),Z2574,Z2574⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3663,Z7296,(R (R u72 Z404 72) u104 104)⟩,⟨Z1155,(R Z4456 u56 56),Z1155,Z1155⟩,⟨(R u101 Z1897 101),Z5195,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2760,Z6791,Z2760,Z2760⟩⟩,⟨⟨Z687,Z3875,Z7502,Z687⟩,⟨(R (R Z1357 u74 74) u89 89),Z4592,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2188,(R Z5401 u48 48),Z2188,Z2188⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),Z6917,(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4166,Z7673,(R (R Z799 u8 8) u48 48)⟩,⟨Z1517,Z4722,Z1517,Z1517⟩,⟨(R Z2354 u38 38),Z5587,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3210 u128 128),(R (R Z7039 u10 10) u74 74),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3509,(R (R Z7199 u10 10) u74 74),(R u72 Z173 72)⟩,⟨(R Z1015 u52 52),(R Z4344 u48 48),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1726,Z5112,Z1726,Z1726⟩,⟨(R (R Z2616 u52 52) u59 59),(R Z5850 u48 48),(R (R Z2616 u52 52) u59 59),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨(R u27 Z529 27),Z3721,Z7338,(R u27 Z529 27)⟩,⟨(R Z1196 u85 85),Z4492,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5244,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2797,(R (R Z6816 u21 21) u85 85),Z2797,Z2797⟩⟩,⟨⟨(R Z719 u74 74),Z4062,Z7534,(R Z719 u74 74)⟩,⟨(R u27 Z1398 27),Z4626,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2253 108),Z5452,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 Z2977 121),Z6940,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u72 Z817 72),Z4198,Z7754,(R u72 Z817 72)⟩,⟨Z1538,Z4919,Z1538,Z1538⟩,⟨Z2398,Z5644,Z2398,Z2398⟩,⟨(R Z3263 u123 123),(R (R Z7069 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 (R (R Z3285 u48 48) u56 56) 64),(R (R Z7082 u21 21) u85 85),(R u1 Z6 1)⟩,⟨Z822,Z4208,Z7766,Z822⟩,⟨Z1543,Z4967,Z1543,Z1543⟩,⟨(R Z2407 u48 48),Z5666,(R Z2407 u48 48),(R Z2407 u48 48)⟩⟩,⟨⟨(R u72 Z185 72),Z3527,(R (R Z7205 u10 10) u74 74),(R u72 Z185 72)⟩,⟨(R u116 Z1022 116),Z4358,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1759,Z5119,Z1759,Z1759⟩,⟨(R u116 Z2626 116),(R Z5869 u56 56),(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u91 Z554 91),Z3747,Z7357,(R u91 Z554 91)⟩,⟨Z1201,Z4502,Z1201,Z1201⟩,⟨(R u37 Z1971 37),Z5255,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2803,Z6826,Z2803,Z2803⟩⟩,⟨⟨Z724,Z4076,Z7555,Z724⟩,⟨(R u27 Z1403 27),Z4640,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2258 108),Z5462,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),Z6947,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3351,(R (R Z7105 u21 21) u85 85),(R u65 Z27 65)⟩,⟨Z905,Z4246,Z905,Z905⟩,⟨(R u27 Z1565 27),(R Z5036 u48 48),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2434,(R Z5710 u48 48),Z2434,Z2434⟩⟩,⟨⟨(R u72 Z285 72),Z3569,(R (R Z7229 u10 10) u74 74),(R u72 Z285 72)⟩,⟨Z1108,(R Z4396 u48 48),Z1108,Z1108⟩,⟨(R u40 Z1819 40),Z5138,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u116 Z2686 116),(R (R Z6735 u21 21) u85 85),(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z608,Z3792,(R (R Z7420 u21 21) u85 85),Z608⟩,⟨Z1234,Z4536,Z1234,Z1234⟩,⟨Z2064,(R Z5309 u56 56),Z2064,Z2064⟩,⟨Z2841,Z6872,Z2841,Z2841⟩⟩,⟨⟨Z752,Z4112,(R (R Z7586 u21 21) u85 85),Z752⟩,⟨(R (R Z1469 u21 21) u25 25),(R Z4668 u48 48),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u108 Z2274 108),Z5496,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3138 121),Z6972,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3401,Z7139,(R u65 Z64 65)⟩,⟨Z935,(R Z4286 u48 48),Z935,Z935⟩,⟨Z1606,Z5071,Z1606,Z1606⟩,⟨Z2559,(R (R Z5770 u48 48) u56 56),Z2559,Z2559⟩⟩,⟨⟨(R u72 Z384 72),Z3615,(R (R Z7260 u10 10) u74 74),(R u72 Z384 72)⟩,⟨Z1139,Z4432,Z1139,Z1139⟩,⟨(R u37 Z1881 37),(R Z5177 u48 48),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R u37 Z2706 37),(R (R Z6759 u10 10) u74 74),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z669,Z3841,Z7480,Z669⟩,⟨Z1322,Z4570,Z1322,Z1322⟩,⟨(R (R Z2140 u10 10) u44 44),Z5360,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u57 Z2915 57),(R (R Z6902 u10 10) u74 74),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z772,Z4144,Z7633,Z772⟩,⟨Z1506,Z4700,Z1506,Z1506⟩,⟨(R u101 Z2317 101),(R Z5552 u48 48),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3192,Z7003,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3465,(R (R Z7182 u10 10) u74 74),(R u65 Z125 65)⟩,⟨Z989,Z4318,Z989,Z989⟩,⟨(R Z1655 u128 128),(R Z5098 u56 56),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2581 116),(R Z5821 u48 48),(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),Z3694,Z7315,(R (R Z429 u10 10) u25 25)⟩,⟨(R Z1169 u21 21),Z4468,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 Z1903 101),Z5207,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6797,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z699,Z3883,Z7510,Z699⟩,⟨(R u91 Z1379 91),Z4604,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2197 108),(R Z5414 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 Z2950 57),Z6922,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z806,(R Z4176 u56 56),Z7685,Z806⟩,⟨Z1527,Z4732,Z1527,Z1527⟩,⟨Z2369,(R Z5594 u56 56),Z2369,Z2369⟩,⟨(R u64 Z3220 64),(R (R Z7044 u10 10) u74 74),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u64 (R (R Z3290 u48 48) u56 56) 64),Z7086,(R u1 Z10 1)⟩,⟨(R (R Z852 u21 21) u25 25),Z4218,Z7788,(R (R Z852 u21 21) u25 25)⟩,⟨Z1547,Z4985,Z1547,Z1547⟩,⟨Z2416,(R Z5688 u48 48),Z2416,Z2416⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3539,(R (R Z7212 u10 10) u74 74),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u116 Z1028 116),Z4366,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1763,(R Z5123 u56 56),Z1763,Z1763⟩,⟨(R Z2646 u123 123),(R (R Z6714 u10 10) u74 74),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨Z565,Z3756,Z7383,Z565⟩,⟨Z1212,Z4512,Z1212,Z1212⟩,⟨(R u101 Z1995 101),Z5266,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2819,Z6837,Z2819,Z2819⟩⟩,⟨⟨Z731,Z4084,(R (R Z7567 u21 21) u85 85),Z731⟩,⟨(R u91 Z1423 91),Z4648,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2262 108),Z5472,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),Z6953,(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3372,Z7113,(R u65 Z31 65)⟩,⟨Z911,Z4256,Z911,Z911⟩,⟨(R u27 Z1572 27),Z5042,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u108 Z2474 108),Z5723,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨Z300,Z3575,(R (R Z7236 u10 10) u74 74),Z300⟩,⟨Z1112,Z4404,Z1112,Z1112⟩,⟨(R u108 Z1846 108),(R Z5150 u48 48),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2690 116),Z6742,(R u116 Z2690 116),(R u116 Z2690 116)⟩⟩,⟨⟨(R Z612 u74 74),Z3814,Z7428,(R Z612 u74 74)⟩,⟨Z1238,Z4544,Z1238,Z1238⟩,⟨(R u57 Z2076 57),Z5325,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2852,Z6886,Z2852,Z2852⟩⟩,⟨⟨Z757,Z4120,(R (R Z7594 u21 21) u85 85),Z757⟩,⟨Z1483,Z4676,Z1483,Z1483⟩,⟨(R u37 Z2281 37),(R Z5504 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3149 121),Z6979,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3433,Z7158,(R u65 Z71 65)⟩,⟨(R u27 Z945 27),Z4294,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u64 Z1622 64),Z5080,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R Z2563 u52 52),Z5782,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R u72 Z391 72),Z3633,(R (R Z7280 u10 10) u74 74),(R u72 Z391 72)⟩,⟨(R Z1143 u85 85),Z4440,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z1890 101),Z5184,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2729 101),Z6765,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z674,Z3860,(R (R Z7491 u21 21) u85 85),Z674⟩,⟨(R (R Z1331 u10 10) u25 25),(R Z4576 u56 56),(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨Z2148,(R Z5386 u56 56),Z2148,Z2148⟩,⟨(R u57 Z2926 57),(R (R Z6906 u10 10) u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z776,Z4152,Z7647,Z776⟩,⟨Z1510,Z4708,Z1510,Z1510⟩,⟨Z2329,(R Z5570 u48 48),Z2329,Z2329⟩,⟨Z3202,Z7022,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3473,(R (R (R (R Z7189 u10 10) u21 21) u74 74) u85 85),(R u65 Z130 65)⟩,⟨Z1001,Z4328,Z1001,Z1001⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5102,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2585,(R Z5841 u48 48),Z2585,Z2585⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z3710,(R (R Z7323 u21 21) u85 85),(R (R Z455 u74 74) u89 89)⟩,⟨Z1181,Z4476,Z1181,Z1181⟩,⟨(R u101 Z1938 101),Z5219,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2784,(R (R Z6806 u21 21) u85 85),Z2784,Z2784⟩⟩,⟨⟨Z706,Z3891,Z7520,Z706⟩,⟨(R u91 Z1388 91),Z4612,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2203 108),Z5432,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 Z2954 57),Z6930,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z810,Z4184,Z7699,Z810⟩,⟨Z1531,Z4908,Z1531,Z1531⟩,⟨Z2377,(R Z5604 u56 56),Z2377,Z2377⟩,⟨Z3251,(R (R Z7051 u10 10) u74 74),Z3251,Z3251⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z7093,(R u65 Z19 65)⟩,⟨Z883,(R Z4228 u48 48),Z7835,Z883⟩,⟨Z1551,Z4994,Z1551,Z1551⟩,⟨Z2425,Z5695,Z2425,Z2425⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3545,(R (R (R (R Z7217 u10 10) u21 21) u74 74) u85 85),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1032,Z4376,Z1032,Z1032⟩,⟨Z1788,Z5128,Z1788,Z1788⟩,⟨(R u116 Z2678 116),Z6721,(R u116 Z2678 116),(R u116 Z2678 116)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3776,Z7405,(R (R Z587 u10 10) u44 44)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4520,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1999 101),(R Z5292 u48 48),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R Z2829 u56 56),Z6845,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z735,(R Z4094 u48 48),(R (R Z7573 u21 21) u85 85),Z735⟩,⟨(R u91 Z1427 91),(R Z4656 u48 48),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2266 108),Z5479,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3106 57),(R (R Z6959 u21 21) u85 85),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨Z35,Z3378,Z7119,Z35⟩,⟨Z924,Z4266,Z924,Z924⟩,⟨(R u91 Z1586 91),Z5057,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2516 121),(R Z5736 u48 48),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R Z324 u8 8),Z3589,(R (R Z7243 u10 10) u74 74),(R Z324 u8 8)⟩,⟨(R Z1116 u21 21),Z4412,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨(R u108 Z1853 108),(R Z5158 u48 48),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u116 Z2694 116),(R (R Z6749 u10 10) u74 74),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z631,Z3820,Z7435,Z631⟩,⟨Z1242,Z4552,Z1242,Z1242⟩,⟨(R u121 Z2100 121),(R Z5333 u48 48),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2856,Z6890,Z2856,Z2856⟩⟩,⟨⟨Z761,Z4128,(R (R Z7602 u21 21) u85 85),Z761⟩,⟨(R (R Z1498 u85 85) u89 89),Z4684,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u37 Z2290 37),Z5508,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u64 Z3160 64),Z6986,(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3439,Z7165,(R u1 Z92 1)⟩,⟨(R u91 Z970 91),Z4302,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1627,(R Z5084 u56 56),Z1627,Z1627⟩,⟨(R u116 Z2570 116),Z5788,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3642,(R (R Z7290 u10 10) u74 74),(R (R u72 Z401 72) u104 104)⟩,⟨Z1147,Z4448,Z1147,Z1147⟩,⟨(R u101 Z1894 101),(R Z5189 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2740 101),Z6773,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z681,Z3864,(R (R Z7498 u21 21) u85 85),Z681⟩,⟨(R (R Z1354 u74 74) u89 89),Z4584,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2160,(R Z5398 u48 48),Z2160,Z2160⟩,⟨(R u121 Z2933 121),(R (R Z6912 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z783,Z4160,Z7655,Z783⟩,⟨Z1514,(R Z4716 u56 56),Z1514,Z1514⟩,⟨(R (R Z2350 u38 38) u48 48),Z5579,(R (R Z2350 u38 38) u48 48),(R (R Z2350 u38 38) u48 48)⟩,⟨(R Z3206 u128 128),Z7034,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3491,(R (R Z7193 u10 10) u74 74),(R Z163 u8 8)⟩,⟨(R Z1012 u52 52),Z4336,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5109,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2594,(R (R Z5847 u48 48) u56 56),Z2594,Z2594⟩⟩,⟨⟨(R u27 Z522 27),Z3716,Z7333,(R u27 Z522 27)⟩,⟨Z1193,(R Z4486 u48 48),Z1193,Z1193⟩,⟨(R Z1957 u104 104),Z5235,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2794,(R (R Z6812 u21 21) u85 85),Z2794,Z2794⟩⟩,⟨⟨Z713,Z4054,Z7528,Z713⟩,⟨(R u27 Z1395 27),Z4620,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2250 108),Z5445,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2974 121),Z6935,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u72 Z814 72),Z4192,Z7735,(R u72 Z814 72)⟩,⟨Z1535,Z4915,Z1535,Z1535⟩,⟨Z2381,Z5616,Z2381,Z2381⟩,⟨(R (R Z3259 u123 123) u128 128),Z7058,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R (R Z7098 u21 21) u85 85),(R u65 Z23 65)⟩,⟨Z894,Z4236,Z894,Z894⟩,⟨(R u27 Z1558 27),Z5002,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2430,(R Z5702 u56 56),Z2430,Z2430⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3563,(R (R (R (R Z7224 u10 10) u21 21) u74 74) u85 85),(R (R Z269 u8 8) u38 38)⟩,⟨Z1036,Z4384,Z1036,Z1036⟩,⟨Z1814,(R Z5134 u56 56),Z1814,Z1814⟩,⟨(R u116 Z2682 116),Z6729,(R u116 Z2682 116),(R u116 Z2682 116)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3786,(R (R Z7413 u21 21) u85 85),(R (R Z591 u10 10) u44 44)⟩,⟨(R u72 Z1230 72),(R Z4528 u48 48),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R (R u40 (R (R Z2033 u8 8) u38 38) 40) u48 48),(R Z5296 u48 48),(R (R u40 (R (R Z2033 u8 8) u38 38) 40) u48 48),(R (R u40 (R (R Z2033 u8 8) u38 38) 40) u48 48)⟩,⟨Z2837,Z6853,Z2837,Z2837⟩⟩,⟨⟨Z744,Z4102,(R (R Z7579 u21 21) u85 85),Z744⟩,⟨Z1447,(R (R Z4660 u48 48) u56 56),Z1447,Z1447⟩,⟨(R u108 Z2270 108),(R (R Z5490 u48 48) u56 56),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3123 57),(R (R Z6965 u21 21) u85 85),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3385,Z7131,(R u1 Z41 1)⟩,⟨Z931,Z4276,Z931,Z931⟩,⟨(R u91 Z1596 91),Z5065,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2547,(R Z5748 u56 56),Z2547,Z2547⟩⟩,⟨⟨Z352,Z3595,(R (R Z7252 u10 10) u74 74),Z352⟩,⟨Z1135,Z4424,Z1135,Z1135⟩,⟨(R u116 Z1860 116),(R Z5173 u48 48),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2698 116),(R (R Z6753 u10 10) u74 74),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z657,Z3830,Z7451,Z657⟩,⟨(R u72 Z1246 72),(R Z4562 u48 48),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2117,Z5347,Z2117,Z2117⟩,⟨Z2889,Z6896,Z2889,Z2889⟩⟩,⟨⟨Z766,Z4136,(R (R Z7621 u21 21) u85 85),Z766⟩,⟨Z1502,Z4692,Z1502,Z1502⟩,⟨(R u101 Z2310 101),(R Z5535 u48 48),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u64 Z3173 64),Z6995,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3456,(R (R Z7176 u10 10) u74 74),(R u65 Z115 65)⟩,⟨(R u91 Z979 91),Z4310,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1643,Z5089,Z1643,Z1643⟩,⟨Z2577,Z5805,Z2577,Z2577⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3689,Z7301,(R (R u72 Z405 72) u104 104)⟩,⟨Z1156,Z4460,Z1156,Z1156⟩,⟨(R u101 Z1898 101),Z5196,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2762,(R (R Z6793 u21 21) u85 85),Z2762,Z2762⟩⟩,⟨⟨Z691,Z3879,Z7503,Z691⟩,⟨(R (R Z1358 u74 74) u89 89),(R Z4594 u48 48),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2191 u44 44) u59 59),(R Z5402 u48 48),(R (R Z2191 u44 44) u59 59),(R (R Z2191 u44 44) u59 59)⟩,⟨Z2946,Z6918,Z2946,Z2946⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),Z4168,Z7675,(R (R Z801 u8 8) u48 48)⟩,⟨Z1518,Z4724,Z1518,Z1518⟩,⟨(R (R Z2355 u38 38) u48 48),Z5588,(R (R Z2355 u38 38) u48 48),(R (R Z2355 u38 38) u48 48)⟩,⟨Z3211,(R (R (R (R Z7040 u10 10) u21 21) u74 74) u85 85),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z175,Z3510,(R (R Z7200 u10 10) u74 74),Z175⟩,⟨Z1016,Z4346,Z1016,Z1016⟩,⟨(R Z1734 u38 38),Z5113,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2618 u52 52) u59 59),(R Z5851 u48 48),(R (R Z2618 u52 52) u59 59),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨(R u27 Z531 27),Z3722,Z7344,(R u27 Z531 27)⟩,⟨(R Z1197 u85 85),Z4494,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5248,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2799,Z6819,Z2799,Z2799⟩⟩,⟨⟨(R Z720 u74 74),Z4066,Z7536,(R Z720 u74 74)⟩,⟨(R u27 Z1399 27),Z4628,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2254 108),Z5453,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z6941,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u72 Z818 72),Z4200,Z7756,(R u72 Z818 72)⟩,⟨Z1539,(R Z4930 u48 48),Z1539,Z1539⟩,⟨Z2401,(R Z5649 u56 56),Z2401,Z2401⟩,⟨(R u64 Z3265 64),Z7071,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41457 ok41457)
