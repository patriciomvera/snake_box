import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s19088 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9298276037806919712880) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 6936768493214165762080) (lf 1351717) (lf 1351717)) (lf 5839052823) (lf 3326223)) (node (node (lf 1206988891270258698) (lf 1153024870713393212) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 62126769446959) (lf 140202699612375) (lf 3285391)) (node (node (lf 10268893319) (lf 9445732839631948070920) (lf 10268893319) (lf 10268893319)) (lf 33539064504349) (lf 1966252) (lf 5829873772398985314328)) (node (node (lf 121508719763613) (lf 6936714440123032567822) (lf 121508719763613) (lf 121508719763613)) (lf 14027399367) (lf 16846119099) (lf 9372026939125384740892))) (node (node (node (lf 872488965) (lf 990890333439754248) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 7305703376888051138596) (lf 1384489) (lf 1384489)) (lf 1549291054145634328) (lf 3244321)) (node (node (lf 783713206245908614) (lf 5682236760618164142088) (lf 783713206245908614) (lf 783713206245908614)) (lf 4094074917) (lf 53332689952801) (lf 837753103238774808)) (node (node (lf 828750302635278472) (lf 8117261023746805940236) (lf 828750302635278472) (lf 828750302635278472)) (lf 7084401006900703232156) (lf 70926083956785) (lf 900818891721572376)) (node (node (lf 86441664234464075638292494) (lf 9445579720543152078862) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (lf 1695823) (lf 8658083935) (lf 8264952087519248678956))) (node (node (node (lf 4764852231) (lf 1112477079225761818) (lf 4764852231) (lf 4764852231)) (node (lf 12483674274) (lf 7305757426680649449520) (lf 12483674274) (lf 12483674274)) (lf 16846151899) (lf 3309885)) (node (node (lf 97316510998665) (lf 6493974564656153624584) (lf 97316510998665) (lf 97316510998665)) (lf 1564823) (lf 123710025113761) (lf 837756401773658142)) (node (node (lf 981886983952629915) (lf 7674638245168773726220) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114325151) (lf 2023603) (lf 1144024266716463128)) (node (node (lf 8191210140627843104910) (lf 8117288053041151606810) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 14966972559) (lf 70927023611969) (lf 1135017069743407162))) (node (node (node (lf 1188972293469052932) (lf 1112492473865175088) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11879686309) (lf 8191246184813662093372) (lf 11879686309) (lf 11879686309)) (lf 139103322218709) (lf 3260753)) (node (node (lf 188435) (lf 8117360100739585015816) (lf 188435) (lf 188435)) (lf 16711622809) (lf 15503777959) (lf 1116998270368809024)) (node (node (lf 6241394717) (lf 8191345237617185357836) (lf 6241394717) (lf 6241394717)) (lf 9445602263833815416992) (lf 991351) (lf 7084360458003596869660)) (node (node (lf 123705863954585) (lf 8117414153830718210074) (lf 123705863954585) (lf 123705863954585)) (lf 1080978823360086160) (lf 3178761) (lf 1008923977697722454)))) (node (node (node (node (lf 286727) (lf 630578718045208584) (lf 286727) (lf 286727)) (node (lf 88253503491431971867082756) (lf 8191147090228696973344) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1108007568553951382) (lf 3277077)) (node (node (lf 94567664820356) (lf 1153035865829670992) (lf 94567664820356) (lf 94567664820356)) (lf 11216124835161333661736) (lf 9371954918371161194654) (lf 3252619)) (node (node (lf 14429708439) (lf 6493893502061884063756) (lf 14429708439) (lf 14429708439)) (lf 35738221977629) (lf 7584178279) (lf 7895909108658213191704)) (node (node (lf 990895282853224602) (lf 8191093037137563779086) (lf 990895282853224602) (lf 990895282853224602)) (lf 114912455614601) (lf 17249050875) (lf 900818892124225566))) (node (node (node (lf 2483134469) (lf 806234502648332300) (lf 2483134469) (lf 2483134469)) (node (lf 11879653541) (lf 7305757420083579682852) (lf 11879653541) (lf 11879653541)) (lf 1794139) (lf 3309861)) (node (node (lf 927837191354310790) (lf 6936615357632695353352) (lf 927837191354310790) (lf 927837191354310790)) (lf 1098979476296319140) (lf 6510321697) (lf 1008889889079164952)) (node (node (lf 828750302635278472) (lf 7305631306099873546252) (lf 828750302635278472) (lf 828750302635278472)) (lf 4362592315) (lf 17248952529) (lf 9150395792063801491480)) (node (node (lf 88521357615255) (lf 9445624756539425865742) (lf 88521357615255) (lf 88521357615255)) (lf 5436465167) (lf 1153061708849987774) (lf 1008916279371497518))) (node (node (node (lf 10134560903) (lf 806241101060374560) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 9445579739234849751088) (lf 33538393350157) (lf 33538393350157)) (lf 9224371956933029675162) (lf 3506497)) (node (node (lf 114910844559501) (lf 8191075019440519381000) (lf 114910844559501) (lf 114910844559501)) (lf 4362543157) (lf 141302345474209) (lf 1008900884195442732)) (node (node (lf 2214830107) (lf 7305757406889440149516) (lf 2214830107) (lf 2214830107)) (lf 70922862567457) (lf 1859795) (lf 9371954879332323426328)) (node (node (lf 35736342749213) (lf 7305649328194964455450) (lf 35736342749213) (lf 35736342749213)) (lf 184724396580942) (lf 70926889525313) (lf 9150548936441364922432))) (node (node (node (lf 110511187435657) (lf 990890336124108848) (lf 110511187435657) (lf 110511187435657)) (node (lf 12684992677) (lf 9445669817824467091516) (lf 12684992677) (lf 12684992677)) (lf 1135030266232520916) (lf 3277145)) (node (node (lf 3557007385) (lf 7674692286165279014920) (lf 3557007385) (lf 3557007385)) (lf 94905178124558541550665754) (lf 16711999689) (lf 131954818285680)) (node (node (lf 4093878285) (lf 6493947546356924235790) (lf 4093878285) (lf 4093878285)) (lf 1638532) (lf 2023639) (lf 9371756723147742019612)) (node (node (lf 123708011454621) (lf 8117459189826991996954) (lf 123708011454621) (lf 123708011454621)) (lf 14698586323) (lf 3293449) (lf 1117015866312949856)))) (node (node (node (node (lf 1106053) (lf 806232303356608520) (lf 1106053) (lf 1106053)) (node (lf 810740302977712260) (lf 9445579730438756728864) (lf 810740302977712260) (lf 810740302977712260)) (lf 6510272597) (lf 3195163)) (node (node (lf 9961593097067773902854) (lf 6051162634893771505672) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 8855301943827497320592) (lf 6510338141) (lf 3219847)) (node (node (lf 204823) (lf 8117206980551277395980) (lf 204823) (lf 204823)) (lf 95509714830349899919622172) (lf 8523751471) (lf 8264852997332330070040)) (node (node (lf 1302559) (lf 7674638246268285353998) (lf 1302559) (lf 1302559)) (lf 14027399305) (lf 17249050845) (lf 7084360464600666636328))) (node (node (node (lf 1122437) (lf 990890333708189708) (lf 1122437) (lf 1122437)) (node (lf 11879653513) (lf 9445579732637779984420) (lf 11879653513) (lf 11879653513)) (lf 6376087635) (lf 3309873)) (node (node (lf 114908697059469) (lf 8190993954647226564616) (lf 114908697059469) (lf 114908697059469)) (lf 1564857) (lf 8657838161) (lf 711654512695427100)) (node (node (lf 85232590957989897477251082) (lf 6493992581253686394892) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 4228243487) (lf 17248952497) (lf 7896071238244798824472)) (node (node (lf 105014166282383) (lf 8191345238716696985614) (lf 105014166282383) (lf 105014166282383)) (lf 778319) (lf 70927023841393) (lf 7822284277342989189172))) (node (node (node (lf 13355901063) (lf 990890335050367008) (lf 13355901063) (lf 13355901063)) (node (lf 11879686285) (lf 9445624775231123537968) (lf 11879686285) (lf 11879686285)) (lf 105181121531399715726983196) (lf 3211591)) (node (node (lf 114910844690577) (lf 7305649318299359805448) (lf 114910844690577) (lf 114910844690577)) (lf 12953526453) (lf 1153045214564941984) (lf 1008905282241953844)) (node (node (lf 1946378253) (lf 9445579719443640451084) (lf 1946378253) (lf 1946378253)) (lf 106115691421857) (lf 8389566565) (lf 8264852999531353325596)) (node (node (lf 53330676293663) (lf 6936768489915630878746) (lf 53330676293663) (lf 53330676293663)) (lf 184725470445649) (lf 70926620958785) (lf 9371954901322555981888))) (node (node (node (lf 7379454317793767399558) (lf 936852088599216188) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 4228259887) (lf 8117504250012521594950) (lf 4228259887) (lf 4228259887)) (lf 1135030266232471708) (lf 3342685)) (node (node (lf 10182836931263069306884) (lf 7674737322161552801800) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 16845856923) (lf 136355549855944) (lf 1135030261064368224)) (node (node (lf 88521223397517) (lf 8117261024846317568014) (lf 88521223397517) (lf 88521223397517)) (lf 12027736550504854511682) (lf 17249018041) (lf 7896071240443822080028)) (node (node (lf 123708011454609) (lf 9445723842328297963546) (lf 123708011454609) (lf 123708011454609)) (lf 1744981) (lf 3244301) (lf 9372026969911710318676)))) (node (node (node (node (lf 1335431) (lf 1112485874110955528) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 8191291205416773091360) (lf 6912598055) (lf 6912598055)) (lf 6510272537) (lf 3440927)) (node (node (lf 87420906365063) (lf 7674476113383164837896) (lf 87420906365063) (lf 87420906365063)) (lf 1532083) (lf 6510338129) (lf 3309953)) (node (node (lf 2214797321) (lf 6493947545257412608012) (lf 2214797321) (lf 2214797321)) (lf 139100906021021) (lf 1974385) (lf 9297933715856727310360)) (node (node (lf 34636831121423) (lf 7305757407988951777294) (lf 34636831121423) (lf 34636831121423)) (lf 876635) (lf 16980549821) (lf 7822284270745919422504))) (node (node (node (lf 1105927) (lf 936847138313863182) (lf 1105927) (lf 1105927)) (node (lf 102266259734690) (lf 8117504231320823922724) (lf 102266259734690) (lf 102266259734690)) (lf 14832853203) (lf 3522871)) (node (node (lf 97317584773263) (lf 6936669400828223897608) (lf 97317584773263) (lf 97317584773263)) (lf 1564851) (lf 123710025212113) (lf 864776900026302492)) (node (node (lf 120409073885339) (lf 8191093036038052151308) (lf 120409073885339) (lf 120409073885339)) (lf 12819325087) (lf 2056437) (lf 963880281621315608)) (node (node (lf 122608365592719) (lf 6493974574551758274586) (lf 122608365592719) (lf 122608365592719)) (lf 14966989007) (lf 70927023808609) (lf 1135017069340753972))) (node (node (node (lf 9740061028098481635332) (lf 936847139790258212) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417381) (lf 8191345257408394657840) (lf 1417381) (lf 1417381)) (lf 123709890978005) (lf 3162443)) (node (node (lf 7674638256168252850316) (lf 9445471630853560107016) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12953526425) (lf 1892455) (lf 1008908580776837178)) (node (node (lf 51129237069837) (lf 9445624755439914237964) (lf 51129237069837) (lf 51129237069837)) (lf 7121298999747529801888) (lf 16712114357) (lf 8855193845887406506012)) (node (node (lf 10625756967207516225564) (lf 8191147086930162090010) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 132505178546321) (lf 141304224751841) (lf 9298276011418640646208))) (node (node (node (lf 221195) (lf 999902477677985843) (lf 221195) (lf 221195)) (node (lf 855780697969049742) (lf 8191345275000580702288) (lf 855780697969049742) (lf 855780697969049742)) (lf 105785658228184424664121374) (lf 3277151)) (node (node (lf 10182981059645553131524) (lf 8191291192222633558024) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 35738222026797) (lf 136355549610152) (lf 1144046256412147824)) (node (node (lf 121506572230797) (lf 7674566188674247294990) (lf 121506572230797) (lf 121506572230797)) (lf 963883583378350214) (lf 16980599003) (lf 1135017067730141212)) (node (node (lf 1335331) (lf 7674584212968361459744) (lf 1335331) (lf 1335331)) (lf 134155184283858) (lf 3162383) (lf 9372026976508780085344))))) (node (node (node (node (node (lf 155653) (lf 9372063014101892137072) (lf 155653) (lf 155653)) (node (lf 24741763391523) (lf 7305703374689027883040) (lf 24741763391523) (lf 24741763391523)) (lf 122609976631495) (lf 3178773)) (node (node (lf 9887652997285959254020) (lf 1153057306910392380) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 62126769446953) (lf 122610245099679) (lf 3309935)) (node (node (lf 14429659287) (lf 5682236762817187397644) (lf 14429659287) (lf 14429659287)) (lf 68723570860085) (lf 16913399980) (lf 6641530511643681980440)) (node (node (lf 121508719730829) (lf 7305649321597894688782) (lf 121508719730829) (lf 121508719730829)) (lf 1646791) (lf 2072701) (lf 9298275991627431346204))) (node (node (node (lf 73733) (lf 1112510063367127048) (lf 73733) (lf 73733)) (node (lf 26940786647049) (lf 7674638258362913259556) (lf 26940786647049) (lf 26940786647049)) (lf 12691900407449786155032) (lf 3277089)) (node (node (lf 927828394321764486) (lf 5903597689503081414664) (lf 927828394321764486) (lf 927828394321764486)) (lf 846777897163571364) (lf 70925010329633) (lf 864774701003046936)) (node (node (lf 87971199107208) (lf 6051252709085342334988) (lf 87971199107208) (lf 87971199107208)) (lf 9298023808194401697948) (lf 2105585) (lf 7822230218754297856024)) (node (node (lf 86441664369572614550798358) (lf 7674737325460087685134) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 5436465223) (lf 1153061709118619870) (lf 8264979109117012951084))) (node (node (node (lf 4764917767) (lf 806241100657721370) (lf 4764917767) (lf 4764917767)) (node (lf 1417261) (lf 7674692308155511570480) (lf 1417261) (lf 1417261)) (lf 14967070875) (lf 3350935)) (node (node (lf 114908697043081) (lf 7305631303900850290696) (lf 114908697043081) (lf 114908697043081)) (lf 2023615) (lf 141302345490593) (lf 810740301567524904)) (node (node (lf 981886983818403986) (lf 8117360102938608271372) (lf 981886983818403986) (lf 981886983818403986)) (lf 1581121) (lf 2056419) (lf 8265105198911463276568)) (node (node (lf 8191210140627843072142) (lf 8191075029336124031002) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 999913480378695822) (lf 70926889590897) (lf 9298167921729048674362))) (node (node (node (lf 84122371432583) (lf 891811144321777712) (lf 84122371432583) (lf 84122371432583)) (node (lf 12685025453) (lf 9445624781828193304636) (lf 12685025453) (lf 12685025453)) (lf 123709890928797) (lf 3293521)) (node (node (lf 221203) (lf 8191147077034557440008) (lf 221203) (lf 221203)) (lf 9150449853405299277976) (lf 1108012517094375590) (lf 1135012668878323776)) (node (node (lf 33537319477261) (lf 9445723834631716569100) (lf 33537319477261) (lf 33537319477261)) (lf 581699) (lf 2040055) (lf 900818891990007836)) (node (node (lf 123705863938201) (lf 8191201130125690634266) (lf 123705863938201) (lf 123705863938201)) (lf 1080987069898670224) (lf 3211529) (lf 1080981571735781462)))) (node (node (node (node (lf 548871) (lf 806221308240166920) (lf 548871) (lf 548871)) (node (lf 88255274414894044026257412) (lf 9445525687243228184608) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 1108003719927611542) (lf 3293461)) (node (node (lf 94568470151309) (lf 5239505895649074839560) (lf 94568470151309) (lf 94568470151309)) (lf 97318390276241) (lf 9371954918371161129118) (lf 3424633)) (node (node (lf 7895918115861830975622) (lf 6936615359831718608908) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 68723839311925) (lf 8523751531) (lf 8264843990133075312664)) (node (node (lf 8117414157133615939724) (lf 9445471634152094990350) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1712329) (lf 16980599005) (lf 8265006123018195828766))) (node (node (node (lf 303109) (lf 806241099718197260) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 7674692301558441803812) (lf 12416524453) (lf 12416524453)) (lf 6376104027) (lf 3178801)) (node (node (lf 79724190736521) (lf 7305550239107557474312) (lf 79724190736521) (lf 79724190736521)) (lf 1098981675319574692) (lf 70925010313297) (lf 1080947483117223960)) (node (node (lf 101165808427144) (lf 7674566187574735667212) (lf 101165808427144) (lf 101165808427144)) (lf 4362592303) (lf 17248952497) (lf 9371756720948718764056)) (node (node (lf 88521357615247) (lf 8117504219226196017166) (lf 88521357615247) (lf 88521357615247)) (lf 6375989319) (lf 1148555360443547838) (lf 900822192135553076))) (node (node (node (lf 13355786375) (lf 846775146974248992) (lf 13355786375) (lf 13355786375)) (node (lf 33538124849165) (lf 7674737344151785357360) (lf 33538124849165) (lf 33538124849165)) (lf 1810525) (lf 3522881)) (node (node (lf 97317584773257) (lf 9445453616455050592264) (lf 97317584773257) (lf 97317584773257)) (lf 4362543145) (lf 141302345375905) (lf 1080958478233501740)) (node (node (lf 18143888236557) (lf 7674692288364302270476) (lf 18143888236557) (lf 18143888236557)) (lf 70922862469153) (lf 1728691) (lf 9372026936926361485336)) (node (node (lf 53328528793629) (lf 7674584209669826576410) (lf 53328528793629) (lf 53328528793629)) (lf 184725470322766) (lf 70926889394241) (lf 8855446067257749012544))) (node (node (node (lf 7379382255801213173892) (lf 999897535378866224) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185293) (lf 8191345264005464424508) (lf 11611185293) (lf 11611185293)) (lf 1008927827197329564) (lf 3195229)) (node (node (lf 5704491033) (lf 8117414143935113560072) (lf 5704491033) (lf 5704491033)) (lf 12819341499) (lf 15503794345) (lf 1008923973939626070)) (node (node (lf 6241361933) (lf 6936669404126758780942) (lf 6241361933) (lf 6241361933)) (lf 14228717700) (lf 2039929) (lf 900822190524940316)) (node (node (lf 106113677861009) (lf 8117504225823265783834) (lf 106113677861009) (lf 106113677861009)) (lf 14295916691) (lf 3326217) (lf 1144037464077221984)))) (node (node (node (node (lf 1204357) (lf 1112477078017802248) (lf 1204357) (lf 1204357)) (node (lf 810742502000967812) (lf 7674737335355692335136) (lf 810742502000967812) (lf 810742502000967812)) (lf 8120885333) (lf 3244315)) (node (node (lf 9961593105863866925062) (lf 6493884492663606050824) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 8855301943827363070096) (lf 53332690051153) (lf 3416479)) (node (node (lf 2214797321) (lf 8190993956846249820172) (lf 2214797321) (lf 2214797321)) (lf 95509714816837451367415836) (lf 8523702375) (lf 6862963498122637312024)) (node (node (lf 18144022454287) (lf 8117360104038119899150) (lf 18144022454287) (lf 18144022454287)) (lf 745551) (lf 17249050813) (lf 8855247895680004816936))) (node (node (node (lf 11074117765) (lf 1112510063635562508) (lf 11074117765) (lf 11074117765)) (node (lf 6789194545579406164104) (lf 7674737337554715590692) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 8255168603) (lf 3359031)) (node (node (lf 88520417992841) (lf 9445372551661757775880) (lf 88520417992841) (lf 88520417992841)) (lf 1515687) (lf 6510223393) (lf 774704907478728732)) (node (node (lf 85232590957988797898440714) (lf 7305649320498383061004) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12953575599) (lf 16174948529) (lf 8265006119719660945432)) (node (node (lf 122606352326799) (lf 9445723835731228196878) (lf 122606352326799) (lf 122606352326799)) (lf 6375989263) (lf 70927023841377) (lf 8265006135112823734324))) (node (node (node (lf 13356032135) (lf 806241101328810020) (lf 13356032135) (lf 13356032135)) (node (lf 1450157) (lf 8117504237917893689392) (lf 1450157) (lf 1450157)) (lf 12839492374438441861148) (lf 3227975)) (node (node (lf 6493974569610265067656) (lf 7674584199774221926408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12416622761) (lf 1153045214564843680) (lf 1116991673299042356)) (node (node (lf 4093878299) (lf 7674737324360576057356) (lf 4093878299) (lf 4093878299)) (lf 106115557171361) (lf 8389566517) (lf 6420223628153316507676)) (node (node (lf 35736342732825) (lf 7305703371390492999706) (lf 35736342732825) (lf 35736342732825)) (lf 132505178595473) (lf 70926084087873) (lf 9150666030031676768320))) (node (node (node (lf 7379454317793767399556) (lf 936852084572684348) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 3288719375) (lf 8191291226307494019142) (lf 3288719375) (lf 3288719375)) (lf 1826911) (lf 3162463)) (node (node (lf 10182981046451145162756) (lf 8117459179931387346952) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 9224227824150620029082) (lf 136355549855912) (lf 1144037460319125600)) (node (node (lf 103914654638235) (lf 8191048001141289992206) (lf 103914654638235) (lf 103914654638235)) (lf 12027664488512300269574) (lf 1153058410315284664) (lf 8265006121918684200988)) (node (node (lf 8264866511433774596240) (lf 6493992592248802672672) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 761941) (lf 3260685) (lf 9371954913417183887446)))) (node (node (node (node (lf 1335443) (lf 891811141637423112) (lf 1335443) (lf 1335443)) (node (lf 11745435815) (lf 9445669802431304302624) (lf 11745435815) (lf 11745435815)) (lf 8120885273) (lf 3490079)) (node (node (lf 96216999387271) (lf 8117197971152999383048) (lf 96216999387271) (lf 96216999387271)) (lf 1466531) (lf 8657838175) (lf 702645114417414168)) (node (node (lf 3825410057) (lf 6936669403027247153164) (lf 3825410057) (lf 3825410057)) (lf 139101174472885) (lf 8657969233) (lf 9371720692151699734552)) (node (node (lf 52229017165839) (lf 7674692289463813898254) (lf 52229017165839) (lf 52229017165839)) (lf 12175328519692063621130) (lf 16980353213) (lf 7896071247040891846696))) (node (node (node (lf 1006706695) (lf 720660606197432346) (lf 1006706695) (lf 1006706695)) (node (lf 11678351522) (lf 8191291207615796346916) (lf 11678351522) (lf 11678351522)) (lf 16846135515) (lf 3359035)) (node (node (lf 114909770817679) (lf 7674539163777948139528) (lf 114909770817679) (lf 114909770817679)) (lf 1466535) (lf 141302345490653) (lf 109961632940060)) (node (node (lf 120409073901723) (lf 9445471633052583362572) (lf 120409073901723) (lf 120409073901723)) (lf 17114325179) (lf 2007267) (lf 1008916277895102488)) (node (node (lf 7010483411371519295630) (lf 6936696432321592819738) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 14027448463) (lf 70927023808577) (lf 9298167918430513791028))) (node (node (node (lf 1188963496369373188) (lf 846773490995847216) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12684992653) (lf 9445723854422925869104) (lf 12684992653) (lf 12684992653)) (lf 139103322218715) (lf 3178833)) (node (node (lf 7674638256168252850312) (lf 6936768480020026228744) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16711688377) (lf 6913024071) (lf 109964048859200)) (node (node (lf 51131384569883) (lf 8117504218126684389388) (lf 51131384569883) (lf 51131384569883)) (lf 9445602264933595545776) (lf 16980549845) (lf 9371720694350722990108)) (node (node (lf 10625756967207516209176) (lf 9445525683944693301274) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 132506252353681) (lf 141304224751809) (lf 9372062987713613070400))) (node (node (node (lf 1155085) (lf 999902483382517820) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 9445723872015111913552) (lf 1450033) (lf 1450033)) (lf 123710025195735) (lf 3318163)) (node (node (lf 10182981059645553180676) (lf 9445669789237164769288) (lf 10182981059645553180676) (lf 10182981059645553180676)) (lf 35738222026781) (lf 16980517037) (lf 1135043455203901560)) (node (node (lf 121508719730843) (lf 8117288046444081840142) (lf 121508719730843) (lf 121508719730843)) (lf 1035941177416278150) (lf 16980598971) (lf 9150593952646429409308)) (node (node (lf 1351843) (lf 8117306070738196004896) (lf 1351843) (lf 1351843)) (lf 1761367) (lf 3211535) (lf 9298276029010826690656))))) (node (node (node (node (node (lf 90119) (lf 9372081028500401651824) (lf 90119) (lf 90119)) (node (lf 29140078370853) (lf 7674638256163890004000) (lf 29140078370853) (lf 29140078370853)) (lf 122609976533143) (lf 3195157)) (node (node (lf 95118293082253) (lf 1112503470458011718) (lf 95118293082253) (lf 95118293082253)) (lf 11216124826914795126824) (lf 9371954918371161194702) (lf 3391859)) (node (node (lf 10671546515) (lf 5903597691702104670220) (lf 10671546515) (lf 10671546515)) (lf 68723570860061) (lf 2064556) (lf 7084252369413516525592)) (node (node (lf 846764701413228684) (lf 7674584203072756809742) (lf 846764701413228684) (lf 846764701413228684)) (lf 13490512009) (lf 70926889361469) (lf 9372062967922403770396))) (node (node (node (lf 2483101701) (lf 806222408020246540) (lf 2483101701) (lf 2483101701)) (node (lf 11342766245) (lf 8117360116132747804708) (lf 11342766245) (lf 11342766245)) (lf 1549304248956272664) (lf 3326241)) (node (node (lf 927837190414786694) (lf 6051171642093026263048) (lf 927837190414786694) (lf 927837190414786694)) (lf 9002857885867424759972) (lf 6510321745) (lf 109961364504600)) (node (node (lf 101165808427158) (lf 6493974566855176880140) (lf 101165808427158) (lf 101165808427158)) (lf 9298010295745849426076) (lf 1974481) (lf 7896017195049270280216)) (node (node (lf 86441664369572614550765582) (lf 8117459183229922230286) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 6376005711) (lf 1153061709118619838) (lf 8265006130714777223212))) (node (node (node (lf 4765048839) (lf 1112511164086730778) (lf 4765048839) (lf 4765048839)) (node (lf 33538393350181) (lf 8117414165925346115632) (lf 33538393350181) (lf 33538393350181)) (lf 14698569883) (lf 3375425)) (node (node (lf 97317584773261) (lf 7674566185375712411656) (lf 97317584773261) (lf 97317584773261)) (lf 2023575) (lf 141302345474257) (lf 864785696119324716)) (node (node (lf 981886983952621714) (lf 8191147079233580695564) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738221944865) (lf 2056403) (lf 1008889886126374936)) (node (node (lf 1318945) (lf 9445453626350655242266) (lf 1318945) (lf 1318945)) (lf 1712209) (lf 70926889590881) (lf 1080973874617516096))) (node (node (node (lf 110510650499207) (lf 936847140595564592) (lf 110510650499207) (lf 110510650499207)) (node (lf 11879686285) (lf 8117504244514963456060) (lf 11879686285) (lf 11879686285)) (lf 139103322218653) (lf 3342673)) (node (node (lf 10403111059) (lf 9445525674049088651272) (lf 10403111059) (lf 10403111059)) (lf 1531963) (lf 16712081639) (lf 1144019868133081152)) (node (node (lf 51129505521677) (lf 9445732841830971326476) (lf 51129505521677) (lf 51129505521677)) (lf 1736904) (lf 2089207) (lf 7896017197248293535772)) (node (node (lf 106113677893777) (lf 9445579727140221845530) (lf 106113677893777) (lf 106113677893777)) (lf 1080987069898621072) (lf 3227913) (lf 1117010368754810966)))) (node (node (node (node (lf 286739) (lf 630578722608611336) (lf 286739) (lf 286739)) (node (lf 810742502202319010) (lf 7674692299359418548256) (lf 810742502202319010) (lf 810742502202319010)) (lf 1108007568553853078) (lf 3326229)) (node (node (lf 94568470126724) (lf 5682227753418909384712) (lf 94568470126724) (lf 94568470126724)) (lf 7084346957107568115856) (lf 9371954918370892693662) (lf 3449251)) (node (node (lf 1253401) (lf 7305550241306580729868) (lf 1253401) (lf 1253401)) (lf 68723570810909) (lf 7584178223) (lf 9371648634557661675544)) (node (node (lf 990895282651873420) (lf 6936768483318561112078) (lf 990895282651873420) (lf 990895282651873420)) (lf 14027399305) (lf 16980598973) (lf 9150666011339979096094))) (node (node (node (lf 9463472261) (lf 1112485874379390988) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 8117414159328276348964) (lf 11342749833) (lf 11342749833)) (lf 8255152219) (lf 3211569)) (node (node (lf 88520417992845) (lf 7674485120582419595272) (lf 88520417992845) (lf 88520417992845)) (lf 93696104730989123072213014) (lf 53332555735073) (lf 1116976280136253464)) (node (node (lf 1269787) (lf 8117288045344570212364) (lf 1269787) (lf 1269787)) (lf 4362592287) (lf 16174948529) (lf 7084387477402337886232)) (node (node (lf 122606352326811) (lf 8191291195521168441358) (lf 122606352326811) (lf 122606352326811)) (lf 647239) (lf 2105473) (lf 8264979113515059462196))) (node (node (node (lf 10134610055) (lf 936836688792412192) (lf 10134610055) (lf 10134610055)) (node (lf 11879686309) (lf 8117459201921619902512) (lf 11879686309) (lf 11879686309)) (lf 12839492374438441861204) (lf 3547567)) (node (node (lf 114909770817673) (lf 6493992579054663139336) (lf 114909770817673) (lf 114909770817673)) (lf 8120705081) (lf 1153045214564942032) (lf 837768496401563700)) (node (node (lf 33537319477275) (lf 8117414146134136815628) (lf 33537319477275) (lf 33537319477275)) (lf 96718788228421268288241712) (lf 9224480056518695862450) (lf 7084261378811794538524)) (node (node (lf 35736342749209) (lf 8117306067439661121562) (lf 35736342749209) (lf 35736342749209)) (lf 1513271053890756686) (lf 70926621089889) (lf 9150593972437638709312))) (node (node (node (lf 7379454313395251101828) (lf 1153019922709741616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12684992653) (lf 9445723861019995635772) (lf 12684992653) (lf 12684992653)) (lf 1135030266232520860) (lf 3244381)) (node (node (lf 5704687641) (lf 8191201120230085984264) (lf 5704687641) (lf 5704687641)) (lf 12685107355) (lf 16174882985) (lf 1144031962760986710)) (node (node (lf 6241624093) (lf 7305604285601620901902) (lf 6241624093) (lf 6241624093)) (lf 1736836) (lf 8658034745) (lf 8264979100320919928860)) (node (node (lf 123705863905425) (lf 8191291202118238208026) (lf 123705863905425) (lf 123705863905425)) (lf 14698602707) (lf 3178765) (lf 1117024662405972080)))) (node (node (node (node (lf 1335429) (lf 806234502379896840) (lf 1335429) (lf 1335429)) (node (lf 810742502202318980) (lf 8117459193125526880288) (lf 810742502202318980) (lf 810742502202318980)) (lf 5839167513) (lf 3277083)) (node (node (lf 9961593105864873598986) (lf 6936606350433440595976) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 483379) (lf 70925010329693) (lf 3539325)) (node (node (lf 270361) (lf 9445372553860781031436) (lf 270361) (lf 270361)) (lf 139100906021045) (lf 8523702319) (lf 7084324427007554584600)) (node (node (lf 52229017165851) (lf 8191147080333092323342) (lf 52229017165851) (lf 52229017165851)) (lf 876623) (lf 141304224522429) (lf 9297969753449839362088))) (node (node (node (lf 1155205) (lf 806241099852414990) (lf 1155205) (lf 1155205)) (node (lf 11745468579) (lf 8117459195324550135844) (lf 11745468579) (lf 11745468579)) (lf 6376087579) (lf 3408183)) (node (node (lf 97316511015049) (lf 5903651732698609958920) (lf 97316511015049) (lf 97316511015049)) (lf 1515671) (lf 8657838113) (lf 810733704497758236)) (node (node (lf 120407194837147) (lf 7674584201973245181964) (lf 120407194837147) (lf 120407194837147)) (lf 17114341567) (lf 141303419117745) (lf 9298023787849274884120)) (node (node (lf 122606218076303) (lf 9445732842930482954254) (lf 122606218076303) (lf 122606218076303)) (lf 647183) (lf 70927023841345) (lf 8855301945472603127860))) (node (node (node (lf 7305658333200028598407) (lf 846775147242684452) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12684992677) (lf 8191291214212866113584) (lf 12684992677) (lf 12684992677)) (lf 12839492372788973043740) (lf 3260743)) (node (node (lf 7674566190327676371080) (lf 8117306057544056471560) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12416622745) (lf 1153045214430625952) (lf 1144013271063314484)) (node (node (lf 6241361947) (lf 8117459182130410602508) (lf 6241361947) (lf 6241361947)) (lf 106115557105825) (lf 16980582645) (lf 6641584557038233780252)) (node (node (lf 53330676293657) (lf 7674638252865355120666) (lf 53330676293657) (lf 53330676293657)) (lf 132506252353737) (lf 116061638510497148122693696) (lf 9298239982621621616704))) (node (node (node (lf 106507) (lf 1112503469786923068) (lf 106507) (lf 106507)) (node (lf 11879702671) (lf 9445669823322025230406) (lf 11879702671) (lf 11879702671)) (lf 105785658228184424664186958) (lf 3211615)) (node (node (lf 10182981059645553180690) (lf 8191246156226359771144) (lf 10182981059645553180690) (lf 10182981059645553180690)) (lf 1548349) (lf 131956832010408) (lf 1117024658647875696)) (node (node (lf 121506840682651) (lf 6051252710184853962766) (lf 121506840682651) (lf 121506840682651)) (lf 12027736546106338197510) (lf 8389615675) (lf 8855301932278463594524)) (node (node (lf 8265006124671624773784) (lf 6936714450018637217824) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 14832804051) (lf 3293453) (lf 9372026971011221946454)))) (node (node (node (node (lf 89070240841860) (lf 936847137911209992) (lf 89070240841860) (lf 89070240841860)) (node (lf 15503532199) (lf 8191345248612301635616) (lf 15503532199) (lf 15503532199)) (lf 8120868889) (lf 3178785)) (node (node (lf 96217938927759) (lf 8190984947447971807240) (lf 96217938927759) (lf 96217938927759)) (lf 1466515) (lf 6510338081) (lf 774702708455473176)) (node (node (lf 88520954929289) (lf 7305604284502109274124) (lf 88520954929289) (lf 88520954929289)) (lf 139100905971869) (lf 8657969201) (lf 900815593186639896)) (node (node (lf 52231030448159) (lf 8117414147233648443406) (lf 52231030448159) (lf 52231030448159)) (lf 1794255) (lf 9445872513900345000124) (lf 9150449844055423057960))) (node (node (node (lf 4764803079) (lf 806232304564568090) (lf 4764803079) (lf 4764803079)) (node (lf 12483674284) (lf 9445669804630327558180) (lf 12483674284) (lf 12483674284)) (lf 14832853147) (lf 3506491)) (node (node (lf 114910844559503) (lf 8117261021547782684680) (lf 114910844559503) (lf 114910844559503)) (lf 1466519) (lf 123710025212065) (lf 1008892088102420508)) (node (node (lf 837756402579759250) (lf 6936768482219049484300) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819226783) (lf 2007251) (lf 1080973871933161496)) (node (node (lf 8191075032088930599054) (lf 7305631313796454940698) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 14966972615) (lf 70927023743073) (lf 9371954894725486215220))) (node (node (node (lf 1188972292462395396) (lf 846775148047990832) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1548461) (lf 9445732861622180626480) (lf 1548461) (lf 1548461)) (lf 139103053766869) (lf 3211601)) (node (node (lf 7674638256168252833928) (lf 7305703361494888349704) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12416524441) (lf 6912794663) (lf 1008911879311720512)) (node (node (lf 2214830093) (lf 8191291194421656813580) (lf 2214830093) (lf 2214830093)) (lf 9445602264933595480224) (lf 16980549813) (lf 7084333436405832597532)) (node (node (lf 88521357631633) (lf 7305757414586021543962) (lf 88521357631633) (lf 88521357631633)) (lf 1080987069898670280) (lf 3195139) (lf 9372081002112122585152))) (node (node (node (lf 1206980094170578948) (lf 999902479355985980) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 35737416622121) (lf 9445732879214366670928) (lf 35737416622121) (lf 35737416622121)) (lf 123710025162959) (lf 3342687)) (node (node (lf 10268893331) (lf 8191345235418162102280) (lf 10268893331) (lf 10268893331)) (lf 68723839311931) (lf 2064624) (lf 1144050654458658936)) (node (node (lf 103914654638221) (lf 8191075022739054264334) (lf 103914654638221) (lf 103914654638221)) (lf 1035945575462789254) (lf 17114816731) (lf 9298167905236374257692)) (node (node (lf 1368227) (lf 8191093047033168429088) (lf 1368227) (lf 1368227)) (lf 5839151175) (lf 3244303) (lf 9372063005305799114848))))) (node (node (node (node (node (lf 155655) (lf 9372081032898448162936) (lf 155655) (lf 155655)) (node (lf 55528894341157) (lf 8117360113933724549152) (lf 55528894341157) (lf 55528894341157)) (lf 1108007568553951430) (lf 3227925)) (node (node (lf 85771571798148) (lf 1112511167710609488) (lf 85771571798148) (lf 85771571798148)) (lf 11216124835161333678124) (lf 8265145767599913156766) (lf 3539315)) (node (node (lf 14429642899) (lf 6051171644292049518604) (lf 14429642899) (lf 14429642899)) (lf 35738221977645) (lf 16913399980) (lf 900805697581842456)) (node (node (lf 990879889489084556) (lf 8117306060842591354894) (lf 990879889489084556) (lf 990879889489084556)) (lf 14027399367) (lf 114852675792889672658288700) (lf 9372080982320913285148))) (node (node (node (lf 106501) (lf 806232303625043980) (lf 106501) (lf 106501)) (node (lf 11879653543) (lf 8191147092427720228900) (lf 11879653543) (lf 11879653543)) (lf 1549304248956256280) (lf 3195173)) (node (node (lf 927837191354318991) (lf 6493893499862860808200) (lf 927837191354318991) (lf 927837191354318991)) (lf 1098981675520925874) (lf 8657838173) (lf 954846693550620696)) (node (node (lf 101165338640520) (lf 6936696424625011425292) (lf 101165338640520) (lf 101165338640520)) (lf 9298023808193998979228) (lf 1974449) (lf 8264952076524132401176)) (node (node (lf 86441664369572064459407374) (lf 8191246159524894654478) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 663631) (lf 9445881521099733975230) (lf 9371954890327439704108))) (node (node (node (lf 9597689991) (lf 1112479278651703328) (lf 9597689991) (lf 9597689991)) (node (lf 26941055082509) (lf 8191201142220318539824) (lf 26941055082509) (lf 26941055082509)) (lf 16846119067) (lf 3440961)) (node (node (lf 114909770817677) (lf 8117288043145546956808) (lf 114909770817677) (lf 114909770817677)) (lf 9076653869361316282518) (lf 123709890896033) (lf 109962706681900)) (node (node (lf 1286173) (lf 9445525676248111906828) (lf 1286173) (lf 1286173)) (lf 70922862567473) (lf 2056371) (lf 8855446045267516456984)) (node (node (lf 18144022470681) (lf 6936714446720102334490) (lf 18144022470681) (lf 18144022470681)) (lf 1513271053890756686) (lf 70926889590849) (lf 7896161332227578953792))) (node (node (node (lf 110510650499205) (lf 1112503468981616688) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460010125) (lf 8191291220809935880252) (lf 103915460010125) (lf 103915460010125)) (lf 139103053717661) (lf 3227993)) (node (node (lf 1946361875) (lf 7305757404690416893960) (lf 1946361875) (lf 1946361875)) (lf 11585104751533025091634) (lf 16175128777) (lf 123158725263456)) (node (node (lf 51131384602653) (lf 5903651735997144842254) (lf 51131384602653) (lf 51131384602653)) (lf 14228717700) (lf 2023655) (lf 8264952078723155656732)) (node (node (lf 123705863938193) (lf 7674737332057157451802) (lf 123705863938193) (lf 123705863938193)) (lf 14430150867) (lf 3260681) (lf 1080987069293920352)))) (node (node (node (node (lf 77978150488493595035746308) (lf 806222407751811080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 774711505958748292) (lf 8191201133424225517600) (lf 774711505958748292) (lf 774711505958748292)) (lf 9076798001593970114710) (lf 3162395)) (node (node (lf 1171471) (lf 5903588682303826657288) (lf 1171471) (lf 1171471)) (lf 8855301943827497320616) (lf 1843297) (lf 3187075)) (node (node (lf 1677910025) (lf 7674485122781442850828) (lf 1677910025) (lf 1677910025)) (lf 95507501207548606221221916) (lf 7584145455) (lf 6641539518842936737816)) (node (node (lf 990895282853224588) (lf 7305703364793423233038) (lf 990895282853224588) (lf 990895282853224588)) (lf 1646729) (lf 17249050869) (lf 6862999535715749363752))) (node (node (node (lf 11074084997) (lf 846775145632071692) (lf 11074084997) (lf 11074084997)) (node (lf 12416589993) (lf 8191201135623248773156) (lf 12416589993) (lf 12416589993)) (lf 6241869851) (lf 3260721)) (node (node (lf 97316511015053) (lf 8117206978352254140424) (lf 97316511015053) (lf 97316511015053)) (lf 1515699) (lf 70925010313249) (lf 1143997877900525592)) (node (node (lf 85232590831888008332066826) (lf 8191075021639542636556) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 4228341791) (lf 17248952529) (lf 7822284261949826400280)) (node (node (lf 88521357582479) (lf 9445669792535699652622) (lf 88521357582479) (lf 88521357582479)) (lf 5302181903) (lf 70927023841401) (lf 900825490670485556))) (node (node (node (lf 13355835527) (lf 936836691409895456) (lf 13355835527) (lf 13355835527)) (node (lf 12685025453) (lf 8191246178216592326704) (lf 12685025453) (lf 12685025453)) (lf 12839366271999406669852) (lf 3162439)) (node (node (lf 114910844559497) (lf 6936714436824497684488) (lf 114910844559497) (lf 114910844559497)) (lf 3825541145) (lf 1013431976714698912) (lf 864790094165835828)) (node (node (lf 51129505521691) (lf 8191201122429109239820) (lf 51129505521691) (lf 51129505521691)) (lf 96718788228421268019740704) (lf 8121131061) (lf 900806797361922076)) (node (node (lf 53328528793625) (lf 9445471640749164757018) (lf 53328528793625) (lf 53328528793625)) (lf 1513271053890756686) (lf 70926621089857) (lf 9298167925027583557696))) (node (node (node (lf 7379454317793297612932) (lf 936852081955274803) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1433647) (lf 9445732868219250393148) (lf 1433647) (lf 1433647)) (lf 1135028616763703452) (lf 3277149)) (node (node (lf 5704687645) (lf 9445579717244617195528) (lf 5704687645) (lf 5704687645)) (lf 12819325083) (lf 16711753897) (lf 123154966806624)) (node (node (lf 51131384569869) (lf 7674539167076483022862) (lf 51131384569869) (lf 51131384569869)) (lf 1630279) (lf 13872528070710259515448) (lf 7822284264148849655836)) (node (node (lf 123708011454617) (lf 8191345245313766752282) (lf 123708011454617) (lf 123708011454617)) (lf 14430134419) (lf 3195149) (lf 1144046260170244208)))) (node (node (node (node (lf 1204359) (lf 806241099449761800) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 8117504229121800667168) (lf 3154452519) (lf 3154452519)) (lf 8120967255) (lf 3326235)) (node (node (lf 81605370723245044522893318) (lf 7305541231908302716936) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1482931) (lf 53332690051105) (lf 3383707)) (node (node (lf 204809) (lf 5903651734897633214476) (lf 204809) (lf 204809)) (lf 103916399599773) (lf 13503584177088205799470) (lf 8264916047727113371672)) (node (node (lf 18144022421519) (lf 9445525677347623534606) (lf 18144022421519) (lf 18144022421519)) (lf 647179) (lf 16980549853) (lf 7084387486198430908456))) (node (node (node (lf 1351813) (lf 891811142040076302) (lf 1351813) (lf 1351813)) (node (lf 12550791341) (lf 8191246171619522560036) (lf 12550791341) (lf 12550791341)) (lf 14967087323) (lf 3424567)) (node (node (lf 114908697059465) (lf 6493947543058389352456) (lf 114908697059465) (lf 114908697059465)) (lf 2023609) (lf 70925010214945) (lf 837755302262030364)) (node (node (lf 102814874558611) (lf 8117306059743079727116) (lf 102814874558611) (lf 102814874558611)) (lf 12819325103) (lf 111830139851395718072385586) (lf 954873082366558232)) (node (node (lf 122606218043535) (lf 6051252716781923729434) (lf 122606218043535) (lf 122606218043535)) (lf 14027448519) (lf 70927023808625) (lf 9371810779537410097204))) (node (node (node (lf 1122313) (lf 891811143516471332) (lf 1122313) (lf 1122313)) (node (lf 11611185293) (lf 9445669811227397324848) (lf 11611185293) (lf 11611185293)) (lf 12839492374438441811996) (lf 3342663)) (node (node (lf 7674638247921714299016) (lf 8191093033839028895752) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 16711622837) (lf 15436898466) (lf 864793392700719162)) (node (node (lf 33537051025421) (lf 8191246158425383026700) (lf 33537051025421) (lf 33537051025421)) (lf 141300197630113) (lf 16712114389) (lf 7084306414808068325404)) (node (node (lf 10625756950164884652056) (lf 8117360110635189665818) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 123709085524113) (lf 116061638510494949099438144) (lf 9372026958916594040896))) (node (node (node (lf 122891) (lf 990895284127760444) (lf 122891) (lf 122891)) (node (lf 12819226767) (lf 9445732873716808532038) (lf 12819226767) (lf 12819226767)) (lf 105784551419033653416149022) (lf 3244383)) (node (node (lf 10182981059645284696068) (lf 8117504215927661133832) (lf 10182981059645284696068) (lf 10182981059645284696068)) (lf 35738222026805) (lf 136354878521512) (lf 1135039057157390448)) (node (node (lf 103914386186381) (lf 7305631307199385174030) (lf 103914386186381) (lf 103914386186381)) (lf 1035945575865450695) (lf 17114833147) (lf 9150449837458353291292)) (node (node (lf 8265006124671624773776) (lf 7305649331493499338784) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 16443482325) (lf 3326221) (lf 9150666047623862812768)))) (node (node (node (node (lf 1089541) (lf 1112503466297262088) (lf 1089541) (lf 1089541)) (node (lf 15503581351) (lf 9445732852826087604256) (lf 15503581351) (lf 15503581351)) (lf 8120967193) (lf 3211553)) (node (node (lf 113811198713999) (lf 9445363544462503018504) (lf 113811198713999) (lf 113811198713999)) (lf 1482805) (lf 70925010329681) (lf 810731505474502680)) (node (node (lf 101715631349897) (lf 7674539165976971395084) (lf 101715631349897) (lf 101715631349897)) (lf 139100905906333) (lf 7583965233) (lf 7084360455804573614104)) (node (node (lf 52228882915343) (lf 8191201123528620867598) (lf 52228882915343) (lf 52228882915343)) (lf 1786062) (lf 2089087) (lf 9298023796645367906344))) (node (node (node (lf 1543626759) (lf 720660610760835098) (lf 1543626759) (lf 1543626759)) (node (lf 12483657890) (lf 9445732855025110859812) (lf 12483657890) (lf 12483657890)) (lf 14967070931) (lf 3277117)) (node (node (lf 88520417976457) (lf 6051252706886319079432) (lf 88520417976457) (lf 88520417976457)) (lf 1564839) (lf 141302345490641) (lf 810734804009386014)) (node (node (lf 981871590655615122) (lf 7305703363693911605260) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325167) (lf 2007219) (lf 1117002668952191000)) (node (node (lf 8191210140627843104918) (lf 7674566195271317061658) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13893165199) (lf 70927023743041) (lf 8265006138411358617658))) (node (node (node (lf 9740061028098481635332) (lf 846773494955343920) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1417357) (lf 7674737350748855124028) (lf 1417357) (lf 1417357)) (lf 121510733455517) (lf 3244369)) (node (node (lf 1204243) (lf 7674638242969750470664) (lf 1204243) (lf 1204243)) (lf 16711622825) (lf 15504007367) (lf 1080969473349779520)) (node (node (lf 4093911069) (lf 9445669791436188024844) (lf 4093911069) (lf 4093911069)) (lf 9445602264933327044768) (lf 16443416757) (lf 8855220867485170778140)) (node (node (lf 123705863954589) (lf 7674692296060883664922) (lf 123705863954589) (lf 123705863954589)) (lf 1008921229322158224) (lf 3227907) (lf 1080980472224153684))) (node (node (node (lf 1206988890263601156) (lf 1112511166368432188) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 62125695688745) (lf 9445732885811436437596) (lf 62125695688745) (lf 62125695688745)) (lf 123710025162911) (lf 3514795)) (node (node (lf 10671562903) (lf 9445723832432693313544) (lf 10671562903) (lf 10671562903)) (lf 33539064504365) (lf 16913399980) (lf 1144052853481914492)) (node (node (lf 121506840682637) (lf 6493992582353198022670) (lf 121506840682637) (lf 121506840682637)) (lf 1035945575865442438) (lf 17114816699) (lf 9371954881531346681884)) (node (node (lf 1859747) (lf 9445471644047699640352) (lf 1859747) (lf 1859747)) (lf 6376054855) (lf 3260687) (lf 9372081019704308629600))))))
set_option maxRecDepth 524288 in
private def p19088 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fa540c07f0002024a34cc0410d230ffc1b9468f877a19ec52f468d80820dca344c3bf009e028a343c03b0bda2a3c049468184e6025233dc273152119ce0238ab28cd30e8c5b9456f87460f2a03cc07915b915962b28ab88ac315842b7413380f204ca098c07902610dc61b1837086eb0d8c1ba412f80f204ba04ac0770129025e03b8096812301dc048437386c60dca321c329150101f603a807c810301d4040408380ea020a156c68d0559185e32186168c1b190c30646018c861802007c691001d189e34886268ccf19ec34c46418cf6190232cc6810cd1177e34485de8ca71a2433346378d12194a1cdc68f0735177634786728a6f1a1c29b439b8cb20e6a156c6370559003e2ee800e8bbf177c0074a91875e01dc54842e98ac60ba2577c3ef15dd2b2e2b28aca8b4715942d145ab8aca16aa2d2c5650b4916a62b285a88ae7158c2b942a7852e0a9a541c5671505138e2b384e2880f15a4203440f8ad2103a204c569081110362b4840c964f0eec5934b8784b21e725c2c0b9009e0efc54d46798d0219e25c1c229041d2d6603f85ef8bde1a445ac443b806e0fdc1b64439887610e25c0c04b070a00c454c4b7f871e1232341c67b0d05145e2d0851696fb0fec1ff8a6715eb0f0421b84bd15e92db62bd823e8c9f193c34785e116d92dce03a8b7296ef02fc5bb4b7b818a2b1a5bcc02316d92dde0bf8b75805a021a5b9c02116e517ae32185ea96e701f42fbc5f70c8619941e54b7182ea1e625b7c5ef0d22178c5b6c11700b501ce118807180e200440394b6b807a2bf2342c1190952076a31ac03d169d085615685370d0a18d2106c215002a08325b4c3e9089110e621c854c9623002402c464d875a2c4231cc2ad0c9a18e2308c6910c212d9e2f18b658d2217ba550c02315412d8e01e8b6180462d3a5afc03706d12a1614c8a8496bb10dc2354b5b802e028a5acc5e300b52d5e2b4804d08190bce14c833905e52d5614c82f2881715a4205460f8c1e03cc347860296a70d141434b518bde1a442f18b4f8232016a5a6c257169707ec11f4b4982d205b44ad467f83ee07cc16c835a8c3719fc30d477188361dc25a3c3f3089d03fe07f81b08db72d1c1ed83d50db52d1e36f83d70f892d1608a802301e52d0e2278b418cd6197259fc2d906b22cf616081269677178c302c6910c092ce62f7834502c62ce259ac52f16692ce6348861f16292cde08a85f30c46076a59ac38b07b92cce01b836c9633030c58c4b31822a03ca303c6890c0d2cbe38f83030e592cb61c583de9657045c030c02300c12ca60fd8210964f011c05b80a2964b14bc1ee4ae9886e2ba2312c6430c4907661a281d896230e9c5884b23898e0f7a590c0c7158d2c7e172823e963b110c0a04b1b83fe090258cc38d07bd2c5e2ad854c961b00cc5864b15893a04640ed4b1382e2021a24ac49508a52c461d88a72961f12fc1f1463f8d0218fa56bc6430bed0e5e1cb839315ad2c3612b808c8c471a04311466b8d2219aa585c4b307a12c2602380ab01452c1e02380b301452c16221813e9607008403f4b0187a20a2457fc6310cc52bf6010805c95f70bb40a046158d02185212ac25515f307ec1074af7853a0a6c00e4a1d894a12cc50e46318cf618c257ac1b3090d29fe332867107920e4c2274a7b95ea29ec24c84a514fd29ee57a8a7b092229f257ac49b0962129c53c4af380260232578c075004e057403e41b180da01ac16e8124835f06bc0d882c6891b00c41b44489891a0e742444aef820e10222d3c5650676169a576c29705aa0a9a575c05b0bf317e434785e095d312f42364ae780fe2b961e48ae38bee190c3324ae18be22b7e02e85e58d1217922aac5630aa90ba61708554852b0a541744add886a067c0974adb85820d7a56cc1e906b92b5e071812e95ab166c2364697951a17b234ac6730d1e196a325c64b0c9a1a5231dc6970c752af60ac88b48347068c345c2ad157a1862323c16d124115de2b285770b450c6e14b831b05a2157415342ab8c8e1a3434541c1852e0aaa0dec1bd05820702569c155122d2b460eb8acf8bde1a4430f45a78afe169a566c565067e16a2152c29705490aa614b82a885cf15d414a82e6959715dc2d2479d83f608ea3cdc0fd024d182634086088f3310f409f42a3852e0a8a319c56902060f9c204434f86560d3c29cc2ad0c6619121b0c79d0f36104c3cc412b8a7215141fc412382560ad4091435d86c20ac41ae4ac98fa21fe42e787fc90031f4c40085b510052b1e0bf8ac5806a021a561c26b00660222560c2bf06b52afe01a8368957b1a3431b4abb806a022255ccab9058216a255cc565081215142d14ab78052091c03f8285156b17bc348862c9567028c052806d00d6042419e82dd150d2ac62f9866f8d0219ba557c1ff0a992ab612f8500955714b41f146298cf618a2554c27301252a9e1dd83e080ff01d403f4aa58a4a1402551c223154300f402e45558aaa15ca54fc25f0111024e03b8092953b09440444a9b84ea029254cc23100d91a4e16c835e8d0b1a4c3424a978d1e193a319c6970c652a5608981d6952700541b44a918082024a547c68f0bf1047608e82c6951b1a3c3074a8b8c221a442fd4a8987760292543c567043a0b1a542c33b0afe0bca0f5c2d903d604a2541c21f09c5089e1178227058d2a0616482f70699) (ReplayFast.packedGroup 6 0xe8461883bf077a266c533819b022a12745c088e90182290c13981d7182a02525c0c03b183103060608b809863252c01a8c3113be05e43ce4c3194be30c44748c33871e2afc4a54c31807a032c50680230c6a038c0658a0d0bc617843088a8f183e0e5c53383c113352e36084840c9297252c5c6848c985f308c2274c29886e0e7a613c3b10735308e306867097e707ec5f941b9836e06e416343ef87de102a08fc497023d2e361c7894b81962834474811912962e344cd815d184e297c1df804f18522e2c2f986231846032c5068191036a075c24e8a66985330a44a580cb141a057409188e9023206143834c27984e252a616cc2b0c692e7631a803d07562e72615c5e316ca2e2a614c94b184e0e0c52f4c27819628344748c0b8042302c31a4c2589da1402611c689015209d406e4bf797ee1532610c2b1037d307e0ca8435025d30760ae8be3169d306e1df839e96a300ec5a84ba7885e064c5d3812e96630fcc5984c198336127460bcc1103ae305631185fe98230ecc608439783260e5c0484c0f81c603ca5c6cb8d181e252a608c19b0121303e01380cb141a057457885f10c0e30442f28b4f181d30460658a0d000e00ec47480311821304e09186a498230d9c1f88b30981f12344744c0d82261a6a5c6c94b019628346068a5f02ba2e325d2c11916e52e361c28ba5019628341c28b8d11d130366068027019628341c7863511d130360658a0d1817178c604cb6515e12e360108b511719301601a879d84be0232065c79d01963014603c0350119301612f80ca980703cc03e8c018c1217ca5ffc4e106f92fd6123807e97bf07fc26b45cb8ab22fd2065c5cb17be1232039c0cb00e52f7e1c785ca978f0ecc0cf809485e715ec1794b0783660f045834bc1899211b2534c0e302a201e2295c52b1457164428140f7853e03da327c6370cd9172e4a588e9178e2f045ef8a430c9e29945348a5f077e013c438887516be0d9451583f1048e088c5c9816b0bea17cc318866f073e2c5c21485190a4611542e5844e94d3193c5328bdf14862d7c515824704462e4c2f885e516d5172e14485cb14d1193e43888750c9e0efc0278bfd86f6137c1b283f717292f7e5c2864e9783252c4cd8bdf14ca2f6c521816b076a09cc5e04bf7888e0bc40a14be184a614025efc94b13362f1c4748be117be2fda5fdcadf17f317e402c4bf79456290c111894b00762bf42f08a8f15bd2f7e29388e9076a2f7a5fac2d70ae52f865e38b5e97bf00ec010879d06d22f7c009811700b6178c2f08b65151e020c048815103222f825e2cbc515212f1e1c18bc697db091c1118bec97e709641074bf196062d9c57e4b6f96de2c0a5f7c25304752fb65818beb8be217945954be7835602a2222c4450a992f1e4a58bc717ce266a5f4c4fd0b2e2e525f3c8e90c9f297c1d6864f14ca2f9601e85ee96fb148c2ce45ef804205ac08b85ef00f9193e01e802116fa193c1b94be396ce01f25e3cbc712952f863cc89de97bf090c2804bdd84b214025e3c8e914be00f4010811700b6178c2f08b65151e2c0c56f8243178d1e763ce848d071e1e725edc25317652f665b28082975f00c45d74bd78b1e1532570c59109f91e763ce8ae117a702b45e8c25f15752b864cd8ae114be2e843ce4ae191d200ec3ce802302fe29940b889df028e0d8c1d7825f001d1e76474879d028e21c443a894b00422b841298259148628ac11180830bea18c45e98a5f17ae0efc0278bd104de0a1428c8b1787060e7c1bd837906ca13f426f83e70af22c5a5ebc8e912961e740a3802115c2094c52180830be2179412c8a2b04462e3c4cd4bd38f3a051c01080830be217941118b6a97a302940ee80a897930cec2bf85aa95c323a44a580210f3a051c5e88a2b15c22ecc5218223010617d42f68631151e2f244cd83bf009e0e7c5e9826f050a2f5628c850097a708f4054813917552f264748adf14852b865e88a2b11d2252c010879d028e297c01e8bb31486088c5708082972b10e41cf4b4d87ce10223cec24317921e7401680bf01111e76474879d14562f241218abb018a02b4521899b150b088c5428adf876a2e52542c03b00462b7c2fe479d979205c44ef80e302fe29942178243028e2b0c05681dd03ce266c01d8b87169a1e7419b8b55150a0e841d985810916299a5e4c94b04862f241218bd1806e07ec5df8bcf8426083c5e6c2d3054d047e215844e823b047c08e4b1f88562c7a5e5cad700f92f265158247178f2ecc5214bc584de2e1a5e1c33716a92f06474868717192abe09c8445088e2abc11f4bbf8a0a156c1b64bbd96ca01f25ddc55b0b392ee621b8bb7877a0e7a5daca970bc12ece293850097631414233836c975f0e14025806a975b038c0aa812e975716041794ba9951e02425d3c6150bfe02425d2c03b11d12e8e00b806a97430e0c55f4b8f8076045c02c4b1f8922113a0fcc04b0039003e071842f00ee2e8413780930bf618440078b8f03f22c7a5d0c23b047a07e417285df0c2604ca3cecb4d0f3a09bc1728093151604ca5cfc025044601725cec3ff0bc22a5c1b94b9b815a2b1a5ccc0c5172f094455d4b9580762aa25c9c16b01012e461f8844e971f10bc0718132971b23a45c5c02100f92e2601d809096e700ec02d464b8076024a2c3c64b0b0d2b761df804f01512ae65b28ab3804e)) (q (ReplayFast.packedGroup 6 0x99a667c4a507992fd60148bf4999b2b7c665ca8f0cb631c2662c4370772331257dc43d02f62bea664c2ed0279331e027801c998b12e42454cc381763132660cadf04e6032a65fc5fd197b17945bc4c678766319a065c0cb0509099e01982669977031c043426784ce023254ac161152932e64a583d0996f009431a4caf807a32ba65ac4c107bd32be657856e85ab0b541514cb3822a075a375c3f30841065e1ff86ea807f00fc0cb809094cf299c02d4c0998121972658c3ad06e9017e02f8b3b01e132be4a5805c96d715bc4a58b6a995b15bc655c65f0bca2d82654c17916e906a607281a9027d114e2298ab1010132661348c98994f310c61d41df83ce077c34443cf89260f3a1b5c03106d53296176823c8d1b0ebc3464ca38966046463d4ca18a4a0f825a5c2591695327e1d383ca811709b40454c9d816e011c07f8b2689bb1a6402084dd0cad326e0b1808298af12c41e4468d952e2a3c020868d01220fec62b4c9983f60bb411f4375807a0dd264bc4b907bd32560108c2d82ca30b2649c3e7192304242044c8f87020d9a646c06b06f2040c0d84bcb88a619c65e58670991703441f24c89897e2c92643c55b07f13206259811919020f42642c1b30d111a5e34b807c9907164c27f4469886e12ec2344bff8d1211fc3734ae587062d7a3dac02118f5014e0298bfe8f630a843da476f806a0db2077c6230cc20f22074c76f01de03ac074472f95ca01f2074c0e90f6103be07787048e070a8438140ef8e3e03bc3974c819296018263fc04f077e0de263ec2c1056204a263dc03b075231e6584805a98ef0e9c5c44c7580fe31ce5b2865d18e30e9c28f83ca98df00ec0804c6d87462e2625983c88727064c5c48393025d31ae018836c8edf1c143b080ed0edd31a61d483c898cf067c5c44c6584ae0222631c16918c3092c0414b59868216a220cc183011904ce0718027083204ca575c2a110a504060108b5881fb040407e801c906f0ea43f4c03b15d6024a3f2c03b007a20da3e0c03b0082225a39fc29b03fe10e230ac03d16f1106630a85f30105105e3e084190e76105c39f4419883610643f447c18fc21ce420f87e4869f09f410b834e812b0ea404a430d861a0c043e04c5f89320f3e1d283ce98bb010401d88dc98b7023400a823e8c5b18b41434ab980a20dea316cab90c5931660718bc7151601e262ac3f318a9315e0c8848698ab05ac61d8ab1089d314e5728af098a301041ba4c4f894a0f22619c149186531361dd83de98970d541484c49888606b4243442d80620e142164bad885e2eb2623c25f047d31161f98b1e98872b8c1e64c41828630fe00d823e987b19745b28c3b804e30e60b5807c986f00f41b943978226052407180f30c062a3c54683968af315e41cf4c35898e0f8a052c04f077e02922bdc55d0af62d541588337170e0a9260ec38706c92ea629283dc892b10ac24a4b83806e07ec5c145ab90ea15ba2b0c3410b5511ae0ba843d08d50aae2b082ab069917e62fc8b888a0f149c01a82650a0d2b5e56b8a7e970300845a0c16500f92c264a583c88a0f02341b684670a0d2aa621e814294cf2ea42f04a65804e0544071807d0bda17c454b860706e6104420c80f294bf0f040d980a2941b2d94506865d0791290e1fb83f50a99283601e85ed0be22a5c2f283730832016a4efc11701e518063008664933712b41e4494b8bd61992474c021183911a62c8846890eb18dc32f48739682115a438c56f0c572b8c03f40cb951e18aa060c94b019623a401680c10e1b051c3ce40cb8e1a032c02b894b0182051c5628bdb01b60efc506814902c2277c6188a6490df0d9c1bc83f508111c3652f80cb00ae252c0608147158a2f6c06d8a0d0292058401189df14ca2e7421e8a670d1f0f041cf468b8af62d52339c025173906de0db80a28aff001c02c456b88820e7a29cc041075e024226ec601182110b61df804b06f619cc1bc43fd876a2aa2171c2e301e50cee2d0870c85c7001c02d429f81c6307a128c57f0676169210ac3c1036a2c22060cb7f0181066629c834c82170f9c1fc40c192962e8447480c1021504de01a8b808183023c52f803d019628340898023018229944378873169e178c2f085e70c0a2a5c3118659075a09441b9837509ba0fcc2548685084e100407981d7065a0b34071868b034d042e06088e914be042c4cd80cb141a299401e83af026e277c089802310de21cc5a785e30bc2179c302866b151e2a5c3118659012630445c4837306ea299c0c8819703320fec10c8443090e123c0ed84db07e60ff421380fb089e153c166842d0429042e52f88e902160f0453382518046032c5ce8a0c8217297c085899a844f047c60886010ce104de0718ba6821723a40658a0d074200f40898023018229944a5803510e221d46198b4f13be178c2f085e70c0a2a3c54b86230cb2024c6088b8906e609bc533819107f61a3c5218251047a048c046823b026e0bbc1f984a90d0a00640fe810b044e03ec2138343058e0a7c2b582e28183252c0608abe872f00ec1cb40c187060302619c02300762d3c2f185e10c222a3c1cb40c19866030207fc0ff00d530561c78abe882310441b940c1818230544ef8c31887a0e7a60ac8e90196283452f81130046252c01a80e30c6a178c30280f307e20db25c0c0af153903064a580cb141a) (ReplayFast.packedGroup 6 0xa3613a828c8d67061c3594d1f8b36347a6b2c5951a3d358e621807e8c7318e40b2814b117922e60b48151117109861da8a66845309841144c578752315a68bc2a10ec50a4e00386908453149c11482931a2d2db65b68bc28d1b0ee425c868c9ac3098c2804be18a5a2f826afc3ff0fe7126c2d087f2941b0e8c5064d5d84c6320a6adc1fd048135662c284569aaf0ecc5334b5d89722d721d7c3af07662982555c0d115552e265c4828e957b149c68d4639957a231a2b6c59b0a090b86170812486730ce40e145378a6e15b431c450f9522143c5c14d5582c6059447545558aaa15cc2ab846e959f052c0eb8acf00f930266048a7e9aa70a6414d824097bf137c5ef4d51898e11b26a6c1690181299e01d8a6686430a5c14c8320851b093c146468d886e1a325b3cb6716e52c760d6817305da2c7229ac53501a235326a7c4450289353626583e49a4717f431b86988e7705444b746a58e7a1a941ed873a9a3f10f40bd846c964b13145924c1f82ea348a607c175087a347a34bc14b0d2e052c60f4471830211c2571cc7115c62fd22fbc5f715652c4e6078b129a97045c0aa80f29a930f040d980a89a8f06443444c0f8022004c05681ab02e2303a6a2cc5f1a8721d43484d4183562dc2193c65f18bd0c8e193823706450cce199835a9a7f0d1c50d4d3d822a34a2317c6230c5d34ee19a85a8984f2f7c2a64b09961218d2002c005184d34e624988c895f300cc12b8af89a6f0e8c1d28a4e9a6b12b452c4d038a42340a699c3ff08ed07660ca81d8943b128450e41d9829a0762690c3bf1a412d6e1e081b516b60512697c42f1a5d34c613780a49a5f053c2274099802e05e43cc8099010d34b611c809b003934ae0bc843d08dd34a60af81da8c1f044c536814901c6183a23bc195086a11da62dc25b05da05dc62d4d278b421f5a692c1791a4710f40a0431b82a205740b589c08527083418d8292836f058c0b78a16809b01340db4d218ace15a4027837e9a3f06ac0a04d1d874e315a315c62b0795346e1318cd2823f059408f4d19875a30da68bc52709fd345613a823c864b0a5c14c83248c7f0a7414c8142861f020c31f830e888f05d40d58b5b0f3111162238444978708fc5e1823a99ef054403e431584260c542824c9b988601f228bc59b03022ba223cc3b10a2d0d3e1ca847885970b2c1a74ba7829e2e9a155c28305552a061d48a8089bb0ebc26e413382a204ca34cc3af0d3132260108c9a872f008c1cb4c5184b233da0f0c0cd03c12c4e0568b1297070ebc628457b87723222126c24d17050c5618a857a9a2700d41b34aef8ad22bba37fc6fd0dca171c37f4d11870e0edc6504aab877213045554d0f887a05d42364d0386960a1a61fc59b1a051a560668d0e8a2b0edc1cf450d85da30fc09e44798856124c2868515079e1a5423c4d0f876e0e245914d0d8c0e1882685c24316df00845b74d09870a1232683c5d905d134161d183749a0710f40bd846e9a0309b40444cff893a0ffc1d5847699fb12e41f14cfb8a5a0f8267cc00707f933de017822d15f133d61c8848c99e70b842b94a9980620e3c54c48ef8bf22dfc4774cf18752313a63bcc0918ed33be2598cb2991b030c016804b076e0e246464ce582060de25dbc443176d303e09f839d01452e26137864a95af0e9424983c894ff0e946724a6f80763042536c149053d09ae13585048c1b29fc2f5860d05c5298e0a48c0e94930edc1c083e094230e2c5af49a187460084506807e92a3195c2f58b788bf333bc2fc8a6312a203041d1803d0bc22a3c54b8c3707f62b5c5088b8914da1a445378af513422b7c5ed8a48971317e4531895101820e8c2f2865f189d2b5e1d185e50cbe2e224a8cad712a233b601a8882972f03245cb4ad795ae29bc67686570bd633be2fc861514c533b62fc8a6319d700f43484ad795ae29b4671c43707720e7a5c7c38b17512b5e2fc8be514c528c665e85f091070e2c1b445f9910625442fc876e906f252c59545f98bf229b441b80c1094a0fc45188a7f0bd61834011811705c528c64418951028e3012441c5f914da20dc0608881894a30ec0b583f315ad20de552852504be0e041db83e116be28c42fc88371492088c121802512a201fc2f885e5110202ec5c789a091030edc2fc8381106e0f8402b88831102034c0278b16906f14b413283e112a2034405e8ce3134117e667385f9076e0e0441b83dd19d311641cf48378a4a17e608b8023018233a41df83bd134229bc41b849904e61ed452482530bf133a6441888117fb0e0c1b4801117f9339e1c183648bf317e44a84bab807623a209dc13b1755339625083c899c728445368b810be217945088021174927961d4899a8bf3279450883b50bf127960bf8c068bf300ec4f285f916c127960c8819313ca2bce0bc8af30f3133861dc83e299bf2a3c1fe4cdd807632fe65f83fc989b14cc1f24b2787ce101a0f0c047164e00c41c68c4d03c201aa613c42b184d32d61238082982f066c60b4aed877232d2348c3ab0d21153e2af8aec85570b2c2a785cf05550a962ae82a48bb7176c16d8554985706046154bc78c022f1a615c59508d90176010803b1856017266dc26f0a320a3a66cc02117b1335e16b8559054918fe31f85f299ab179402c4cd38b36140a56ac18115a9334628f83d096a709145a942678306))) (q (q (ReplayFast.packedGroup 6 0x8fa090c29b052e0842076c14702d605444288309107900be5ed802e81330e8c3a2408585362fba031c0270e5d00be424808510d6048401780991276205a017c8490132205c016814f10c602144358063005e123c15c82bd05320a7441a81c30336010429c85fb0cd6184409e8a6d182e210c07681451a4a10a42278868827b0a6414e8147029204f4421414f85360a740fc4099810a21ac42480990243302441540998226008c14d829d006a007401c805b0bc617842f28611151e197c5368c1115ae210c41a809910d10216424808510d2048440b814f10c606ee1d1803d1956266a0a7c121029e013c41a8849102e008c651414f810a21a457b8035110220aa090c085024104a62218b5a824321a4424853f055e152c15e83f9024a0fcc08a873700ca1a9a042cb7f055e00bc25d853f0ae621b415c835f00c621242a382bd102e04a408c812110ba021435186ad0b761694357412185320a5c1a48b2f0e5a1cd418084650e0902161e282fb01b9018e42485470a7e0ae415782bd052e02141af886d00c6205c2b9812902321ca438f85bb0b4a1caa031c08510da0ae4157835f052e04840a7808505720abc1af8849052e06ec03187ae83770f1449d80d880c721b414d8297053a00b4055801d106a018c390829b053a00b400e83a900720d2442e81d3039a0244547865b052e27943b1818310d1053e032808510da0ae4157835f052e048636782970a8e14fc15c82af0ae61b4c2dd85a50da9021601783c50376053c042881710d6212415c82bd052e089c2678119040e210c0df81950e1d02160a78817010a0f1406d81bb10920484113886b0a960af414b840902321c9439183ff0826218c394804f077e13a41bf4227855e0af40944121902e212415782bd052e04840898720829f02141e2814f00ca314c689804701b1053e0dd886b010a00bc42482b9057a0a5c1f8814f10d2081c42181bf032a01943c4414f90920f141138147029e0a54421422790d6212414d829d127620d406c8227005a00e400e429585720af414c829d027a070c04e8d52840f118c18441bb810a00bc1e2853f0a9612ec0dd806518a6011c06c83f91a2506ee017848f078a0a6c14e80db01ba205c01a801d0072013c43183a30792019e65e865e80cb01940338af6810b212415782bd052e049408a869e805f212404281bb005e12cc4158849040e051c1a18b3715e1081e35e8165029621a41848842805f21241838869095a02140dd882b02ca1af417b885d05fe0a54378831f0d920a5c368829b0dde081c4298213005e0be214ac2970da20a6436c83291056212443481650d7a151c15c82950642190a14ac5750c8a18ec14a812d030d0c1e424808505ee0bfc42e8299052e112c25986d90da20c1c2ba8553064a161c32143258a8e0ae4190c5ad0b6a169437943078b361bc217fc4b30db90bde424808505320a5c17b86d70d9e1b7418184b7095a1b8c436859110d10bde424808509660a6414b86d905ee1b420ddc30710ba0ae41578359010a212414c8297037621a425686d90da20bdc36e41bb810a0ae4157830706b22174424815f06420a6c15e8299052e0a740bc82ff0d9a1b6436b8aeb03a2075401986c10d4200740dd804702410bfe04282b9055e0c1c1ac885d1092057c1908179057a0a5c17f86d10d9e07440ea86bf0d3e06ec49d812085ff0bfc57582f704ae1b12190c299052e1adc35a82f70d710c1e0428849055e0af4183818306122dd44218817024205246064307909221a4256808505f2212414d829d158a00d400e81770072210c0718047106a0ea45d342f9810a212415782bd102e048408986a8810b21241e282af05360af414c829d05f20c1c43484ad06420c9406d881702420584089870b006a0214696408d84da0232192c0ab106a0ea4016886902c2314c01c806506ce0fc4113886b064a210c0718ba6864b110c0bb863e86430f141904307878a0c1c190c0d912760372183c84909660be415c82af03060c24183843708da16541af825b06410c1e421884902920c1a184c43d0c7d0c1e435884905720af442181bf032a1d4217dc1830b3609b419242f9909212cc42e82b9055e0d6442483c50a8e14fc14c829705f221b41a487b30f7e0c0417f83030ee61e943e780850b3a119c63580dc85f30a6414b82f90f661efc18082ff06061dcc3d28d730f9d0be614c829705f21eb4184830b060e1db43e18d730f450be614b82f705fa0bec17c87a10ece1eec6b9c0850b22063a49dc04718a5192628f8816869b24ec49c41a7834e0d3430d86489ae300a44384d5d873a11ba656c03d19592c262c184568e8b00845844327864e33aa39cca0d00fd14c62988d5c8e4f00946b5471787fe1ce218ec7170e8a0c7410387269adf0f046144d6d896e146c1e84d6b875a2c262598b089ad30eb41ff8ceb0b42195433c84749a2b15740e041e183c219da23bc47714d931b65788b650cba31b264ec16b17262ac65588c4498a700c457b47e184a6345233ec02918c114261b8850918bd11de23b86178c2e19f233bc031071a3272193c637064d040e081840c816b02d40238a9885271fac2b287e084170a84105414d8966314a097c3ff032a11dc21a814d0cea19dc3088637052604ba026c3c100992fbe13a8bee9acf16843fa493b8b4224ea4f0c15113c1) (ReplayFast.packedGroup 6 0x1b161118c808d870f2c4a58b728d8331c452346778cee1ac65ed8a468d2b097c044839f002a04ec11f4681941a298233bc0690182147c5e888ed129e19dc1218247145e0bfe5af81fb184a0bfa33bc0690182008429dc3a70c55143e1d18c788193008c25281170a8d01a60348ced129d01a6064806914d62dfc47680210a1e0eec4cf8adf0bf62d9461c450f8a1e29845bf88ed004201a4535853b185a283a29dc38b16fe143c530806914d6328405d899f035223b2287c3b710fe21ec29283af852a004458b41f9869623ba064ca47075e03244a7806914d607e450780cf11da2e042f885e5004202f45d2899e875f14b40fc8a0f00d229ac5cb8a49129e2984287806914d607e45078b97129e05942968a4914c233ec5af83bb145e267c014807d0bda2a3c54b83ae8a1f0e3464a88ec875f143c37441f983f22e5c4a741f981a207e41dd853307160f821c4c5490a760fe20fcc1f9004e01a4535899f075e29841c488ed022e154e5b38c3a871303441c48cfa875f01a4535899f035223b40fc80d1071a33ea0fcc99f00d229ac1db8a610d8606a602085ee80d301a450783af11da2ddc4a780270d2a29840d489e303c2267c2a98a470cf607e42fd455380d2283c1d788ed019a0e342638c4c875f01a450783af01a2291c05d899f0352278c01180c7129e07e42a94411876e0e0459143af80d2283c1d0c4c707160e4e29283e4864b131c1c58cc2837b0ed434040698352278c1d7899f032604540a481bd03ae123c03483a1076e298419280410bfa18dc20883970d8506f60c9814901c6071430f861d16ca184454783930a7223b45308af1191a253a034c1150352278c1d7899f032607140de814900d2061458c8c3311d901a60e286b10e02048c034874e875f0ebc4a780b107762b141c583df08c6344a1d7c1a913c6071403d8185004e05240e281150cee23b4091869b017a291c1d7860914c60fc436085f10bca18d453083810e0d1b060418247166628ba1d7c149004e17cc2f380830c6a091c5308a2f06730e045af41a98352283c1c5811511062dfc292803502460d9427e894f08ce057438340e5802e013c19c879880a30144072837902121e620a0c43d0a29041621e81410286004c00b810510dd0d0e1bb8ab9169906a621e85150d82267c1d781a9019a034406388ed148e253c010811704e61fa20d4c6c1133e0ebc0ba843d098e06a4562894f06861b0e67a88ec8687009c02b811714ce06440f9834303ed1b061dd80bb088d11fe23f8b4c8d7f004c5d1411d84360472229c16b08a51af60b7867c867f0cfc2d246b78026005c03646b5883a1cf2356c54b10021a9e2a586ac8b6316c4400854b0d4d16c62db85bf0b621f62356c5c9100d152e2e785bb0a951a9e2db85af0fa9152e2e38804857b16bc2dc87ce81970af42a584088127032c04946a3893a32ca350cc3b02d62ac2324c03d12a233aa322c0bd19f5190e215849918a918fe0a880628c77350c1e4460d82ba2b4457845bd815632a22d5c499079221d434c459d8b222f022caca97151e143a2c3c26d083115d61368c068aa717ec56f454787e61832274c38d08d9096e12d8aba896f0f040da8129046e029a236c3b9192d104e0d68b7086bf06d42454359817632121a1c2d9024d076624e81d8865300840414325832614e2190c55702150c7e18f83210f9a16fc3fe43218b7a174c3ed431f8b9e17342db87d0861325340aa891a860f16bc37143018a3e0ff430083d085ff00dc10742fb82b201f20abc1570492020a17cc3bb07c50bde2ab8572853b16ac6824227809e0efc1bd41f982a22ef20e1c59b08e1022e0be808a8137088c55b408585360a74663405582a228c45c5401d813602145bf808f05760a6c15e829d003a0a5402a409b810a04f404d81c316fe203a0e1c1f9038620920fcc29500ae1f940fc409b810a026c14d829d003a013c01c893b05ee07e61138bf1044204844d081f885ef24ec40d82f7044e2054014864910e10bde14c8b4a83f307e4431409b8386026c14c8b4b1051026e14d829d003a0bdc04d8d5285ef0abc49d82bb040208cc14b81c3101620ac11186c305420844417429587060da2042c08505760ae409e80ed84f2354a042c037006200d4076880b102a0214571881681db00dc0188035005e0aec157829b05320a5c076882917de082c1088233105620bc28f822305421b0c3c9878f09f61e5417e83050f2207943aa40ed844e00dc00f807f010a03b4506886317da215a076c383077e152c15e8c7f081214fc2a58ce718520fe2032c65d0cb62d945478a80805f084411380ed038600bc14d8299169609041378065105e21545fa85f516ca18c432e8d0311de08e443b84ad19a108e62c882078a4613f2032c02f01da0d1414d8299048209ec15c82af06b2070c1e28065040e037406c809b18a5019601780ed068a082c13d82b9055e0d6427d81c3005e09ec1e2851f0dbe037403287c4826b04d40c542278486082a076c0ed04230974105c29b053208fa076c84b005e070c413824901da31cc04041cb84ae072a0e7c14919dd072e15d82b905360a6413c8238838f072c0e781c70ee5072e39981cb0e09081e14c82970d9e1b5c18186e283f3206c111885683870a6c14c8c46837f036c561414f832233ba0a2c02b041504f614d829904a6)) (q (ReplayFast.packedGroup 6 0x2ac2de808713a2051c14f43ab9102291202ec05d0702290202ec11919d60ffc32a865900b90e6e1dd80bb18690e5e0cd8d5686e712e41dc8b1911b60dcc1b3c36714810dce21b851486cf00f4605893d034e02c44c6868d0bc22d8219ac64911b50cb653689d0861713744c64089805a02ac04442db843609e2164c4ad10e6266a051c68916ae028a160c2db0aa907d62c08bc2825f0eac09741a387760e7a0a7c0b1153d01361dc84c1036602ec02680a70882122c20540e180422e72028cb7f00a2068c52d814f01c22c844a340e18346296c028814f01c2131c661899711ca07d452e8649035229440a089da83eb053c0d18ce314b506a65348a8b18cd053e52b88e50352251c0d18a5b022e053c52881f5132e1ed424c8bb914b907d647281a9128e053c52881a314b6038463f83bf1852014452e8aef074a12646a0806302a2276a0d4c0e1157d068e47280510346295c06289971102251c01a8b13015a021c4ed8147024d068e07088e500a2068c5288ced128e05ac0d4899701762bb452e8ceb0c9e31120d1c0e103462afc4a341a391ca045c011805103460d642a9899683471a8452e412781c610bc01181a281c32394011805101c2251c01a812714ae0e04063839b14a22b1c4ed803d14b6038c5bc83f30bc618146a5412791ca045c0708947004601441648ac5015a265c1c180c518ba0ea45b98a6714a2296c2f081910c922a5c52e8373097a2ba41fd848915960b041588335024e07d2164c051028e05fc0648a5a81c30e2c52b80e1029f220452d8117004600f4506850f171616ac24781690d2e276a028c051029e0e2c52b405180a233d4164405194162394089805118250b2652b82c9128e31dc505414f8592251c5058af116ca19740a788e509660e141e483a314a1053e164894714162bc42f986230be217940ae802700a2302c5d28a51132e053c34442c980a22f420d3c38b08d903861c18a5080a3282c0288a5701c2069c47280dd0046044c25982c914b605842a342c9974229443248d6f14b9069e0558c77128d04260118d6a820b058406440e5807a143a070c05101b60e3c028848d01b501461c58a0b00a233d44728a5b01c22afc06940e189520fcc089802302c2023c058894718761a8462a85f10be610bc30386230cde2cc407d8685152a115c070830b05920cb40d3405194160f4c0288947004e057407288e500620e3405b86c90d82265c3038a5d0c42066c35140e580a2251c01383d300ae034c1c58a0b0cee1b0452e8b9d14a231fc0848ce680a30f4c50580350162030c4cb88e500461b341b383f1072e276c0bc86c114ba2e7452883b700a20414072886e8d9b00ec1c08b6114a21784324868d14b91b261c680b706ce265c08a83f101e6001c60c8a5d0d8312e4358c3b907b90f4e50583d307b22afc67a8365128e23940ae811302461c1c22f839e8d33038c0a980f28d2f347c477468181c61a5a2a2c11514c50fae1f583e902850426084854519ea2392084c10915de297455f8cf5128e239434084c70d42296a340ca5d07e2282c268850d08c61e644ed454587e2130425c8a0b14b6046455f894702ca2e04171c5f10bca181c171448b8a8a10fc19f848a8883121c2448441067d0b9e19782e68cef0eec1ee464b898e0f722a5c59f1002152c3eb463b808229fc3008c108c1f00d412f879d157605fc06d45b1804a2a8a2cfc59f0b610af62dd82bc8b57009c67b450d8046183a23fc1c5143910b612e850c824300dc09043ef877233f21d9c93b08590426084847e820f041c1f7405f8046017a171c02305c50e6e0b88cba86af0e2c06042cf99be1782147cb5d001d099654b868d0d32003a10bcb51170107962998a4883470fcc0d18c231a95068e2528b46821f051c06440c58046129408b8c7a815f17845bc4091875216aa03bc3ab007a01a624c863a80bb1244375400b876601dc547839b00163042007cb7f11da0244530803d0cee003c4cf805d129e02bc52380ad141e01a40608cab18e1024602e8ba1129d017602e8091187629aa048c67711da008402e807f0486003c4cf8091145e2e1c0fd8505013e30c45b6409191da008402e809100fd017603480c111da0084340805d15ca28ba048c2470d61017603d800f133e19dc476806910fe21ec02e8039007a29841df809101ba149c58b4091801e267c5b2865d00d2030433b80b90d8101762f885e511da0084007899f0cee2bf41118a4701722d3c507400f801e094c047867700d2031406a80c1129e23b400780910752051c0f28b8b00ba17b45b28221151e19743258cdb07950246476800f00d20304062894f0042023c33b80d5075202444f18cf702a217b45b2805d151e1974110864b079609bc28c828f06ae0994477409191da003c047867700d2031406a81c50182253c1d4887910fa04b404883cb18d214640878a6b02d630ec255805d0bda23bc1108a8f06ae2e22087c08f0cee01a406280d5087a09942ce88ee8123008401d865b0cbe2a3c2f2864b01222bf402d8331059e085c08781a284cb01a462b80c0818b003c476803b00d203041d4867704ca031450786c902262d846198a670bca278c0c8865f13362bcc53546c9804623b2007c08f0cee01a406b803501b623b401d80c10752097c3ce814702e205fc4f18a6b0046003c1b1829514c1) (q (ReplayFast.packedGroup 6 0x8041578233024a14fc0cc886b077206761ee84bf0ae613e20ccc649102d05fe1c584f4829702c455d41258a4e04920a4c3bf009e31fc273837e827f1a1c58141258a4a0492049c273076a024a092c2bb024a0abc2768b7f16be08ca092c01d025a049409f881d0446048442c4141868e0a1a09fc0ed127620e2076c2bb0572023c076412d803a2192092c523003a222443282b9055e0a6414b821104160d6c06084fb068e1e443cb83030f3d047e010862a80f3282403c8a06823b0c6c08e8921029224b208ec16115a503c60aa89188187009c06140ef87521b0a070c4f9150e13c2061c16b1876300407d40bf808e0282048c5c50b661e1203cc49709262812031c00102de056c48c40558b721e1a025c77b0efa16bc3bf403f807e012c0b589e080970c2401fc16902a6191a00bc02307e6352a000c001007e28045bf88db002e003c0258ac7158a29140a3817113a2008c071811707e603cc3018a8d152e2eb403c8ceb032226343448a4080972dfc46d893d00aa030400b800f074a024452280210002126408b8c7b00c6012c4c64055807e28040008091148a10445208b7f11b6005c02a4091927a005c350800e802f2dfc46d803f1402000401180bf0182005c4c6803b0752045c0628b7914ce29142f18191097a2d94563893d0b562e2c4e88147082607cc0fb82d90f35005e05f80c1007e28040008c8514be29041d38017007200fc5008001018629145638d41127a02444e840c396fe236c01f8a010002220449e8ac51626051c09389d0817f00fc5008001010f0ee42608b2c809704740a889d0807f012c49e803f018204fc025893d007e0304043898d07520532043c087001e012c49e803f018212cc0008689076606440da88db13a204640108ace810f012c49e803f1812030201fc04b127a02fc007803f1482038446d81e1061500fe04389d1007e05045224087817e003c0438a6c817f00fc522800108da13a41c0836711b5021e025893d029604b401f8a45038a184c3038185004e0454071808701e606541f8828e810f184c303804b127a052c096803f148a0714013811501c6061407983f116ba003c546861d0d45012e01f8a4500022b1401a817913a2012c1b9800f032a10d453686110cea33fc52083b70702323c23183de809700fc5228001158a05e44e880c10966012c4c68193075203bc0e7404b818212cc01f8a4500022b140bc89d1022a00d402583b314820e8c05f800f010e185c69940bf807e35bc522404b807e29140e2800102461aa4231836c807f012c01f835680bb008410b404b807e0304025800f077202fa025c04b11b600fc67a80c08097012c4c6819b092e29bc2ff86231529012e025805d007e03041dd80bf8002328202ec00f007e030402e838d11b5012e025893d007e03041dd806d02ca00fc06081e111b62e0425485f30cde2d1a036c429073d012e000844b038a2b1455d84b7031100fe000804b158a051c01f80c911b500fe0e2800100962b142258189028e00fc4c683b3042a003c69b899b0cba19ac622404b910224f201fc04b148201040b083a9095a217c42d89e500c6197432d865f0cca24f43358a8f152e1794329862516c2236c1c78d1307e2115c29c8a9106620ea401f8115017e076a025c9e50cbe1794025806d070a030a025c03900962d8446d406d80da030e06288da80db07140008031175e01b408682dd0186003c1de8ce50249030e0b084ad0856066c30681d7127a187c689866b172102fe5488b83084e08642e382cd033100065bf80bf0186030449e80010755030e46d80bf127a00840008a45018607145a0816501a617c42f983bb0ca6188c33780f114820e0463f83fb0952046434283f3023e115c211800f0b8e23bc083c4bf166903c646d80bf127a00840008a45185a030e46d8a010176263401d80bf127a00042f78a44817f236c67680c1174229041d18001148a313c01e80668003000446d80c3148203c402ac649001d00060618a4101e2003c02a80c1000224f405f80ab140218ec4c640f1886e000449e839f078203c4500817f180903c602a81c5018f2dfc06d40c380022e8449e4055800224f406380c30162263446d8a0106e6003c19a8a6f148217ec0a086110659000603d805519ea000202ac8db020e03c44c6803b00aa290413280ae80ab041c078898d11b60edc02a800f035230c44e8405581e2236c4c6803b176e01544e840f1820e0eec0788c29001d03c608380bb1402236c07880e1148103c608380bb070231fc1fd8a0111b6044c0ae802115e223a42f885f3000e179430386530c4603c40308123093a1a8c58a86a5084a0674155410780f6000649e80c10002041c49e80c100022804684813f98da2902083c1071a122902000c0c101ba035c6b7800f093224f4000800f074a018c0a889d11a82041c5778c7f1481041e1b783c500f6009c5bf88db01ae01dc5068b8b001e16ac0a3843715ea06cc4e88107027d0246532863e8003003c24c83a50792197432d8b65152e0e0c520807701221a4446d898d000202cc14f807c823b003c24c83a5023a0e3c46d80770792290432e83bf16ca111c5c5829f82ba280208ec00f074a04741df8447029a280208ec00f10c22174520807711b6011c14f8a01181e06ac6a080a10d7e1adc19b811c853f30240074087805a) (ReplayFast.packedGroup 6 0x71e12f8c070ede1414233810f1429060e0e38183142a07260878b0c838f071c4944183806e10ec0e3892904ce060a0e3c24d1406082c14d40fb838e07440e681c90e1503d62da85bb0df5000e07d800301e90ece0bb808c85a70b4c27c43a583de1a4a142c337169509a625d828482ff14940bf41558b7e0e92093c155024d041e1dc8106837309a40dc43af871a0daa155c3ed05550eae5ff8c7e874b1464353439987aa13521a0c34115950e561598ac0872700843f44391843a138a1c2c55f03810036006820886ef0ad456d437383220a621b3c173035610b21afc2ed04ba3102097c49d025d0cd6294833486af332c33d433589960be2198c593031d0546477824900a103c60a880f112850cb62338bba8657281c2528a04864b110c1e0835e863700a46314317895e356218ac52314550c2e291858909f90c265e383ce85f302ec17c42ff84d215b217dc3a91ac501fe03f815116fe0ab445c42cd98862fd20a8c16b02a201fc5bf88bc8577166c157c52509f903362638391019a0e4a09ec39d1aa1040612e8cd2812715a42b3837680ff024c0a3816902a2057408d807f027a040401382af0573131c07742af898e045c5b985e1151e0abc324868d15222114007826f0b36097411d8d5108e20fdc39f42af855a2772109c25d0a09040606082af13ce00ec08b8ae502022af410942af8c92145c4f6413d812605740a8811b02d20abc09e8649064a25ac28b8972855f024c03f816901820ab612e856c827b131c192896d01df14941db838707b9024e03f815d02a2046c0b589eb027a275c07789710076149415689e9076e0e1c1ee84cb13e228444e68223048e147404942ad8c9227bc106c4c107722e3a077c0bb0a4a03ba09ec16b00fe05444f5853302ba054408d816b00fe27ac06880ef949204f44f4864913dd01fe0ae8151023605ac03d807f007e0ab4077851b0a6227c2077c11706aa009c07789710172083464f42ad80fe0ab2146c36507ee0e7421c84df09ae00641bd40f78ffa1ffc2e387d080ff01fc121816902a2057408d80f7051a15b44e8428d957a090c08b80270a5617e42588d1d18f6197c4b585e516f200f45c289dc841b197c2f2806104420a3203fc02700fe2d9432e816902a2057408d80f7074e327c68e83c90a3212641068abd0a2e2762106cae111dd03de5f68117004e0e9c28f8c710c56197432f82430c0a17945bc8061000e088407b856d138d03de59983f101ee0832156c15102d601ec01f89d717da273401383a70a3e18ac12181b884af164c29184fe8427275412389ca8307095c0fd818315f100ce12f850500662c345a581fb15f20c64109408b815a022a155c48319210a9e1c183f506c90a7e30d863c853b0d1c1228286853305cc216428f862e1412142c43718550216299808484570fc41b2422584a614aa00bcb2b1676005a10cc17b1551085e2498ca68417090c2828243048e092410b822513f608642c1859313fe082c652822b0235082e11282470486092410b821913f6164c4ff820b108e16642c1827b004e05ac115811b05da08fc00d81ff03fa353c19e807d0be619bc24a89fd036a09e2115c16b004e10bc2538bca844b090c1238249043206e664c81b884330bfc4fa421384260b4c2ae82a6842f14142b6859713ea00dc0fd8bce83072f34109411b96fe086408d824317b626e445a8217136e09144dd8ced180e26fc0a381830192270210bc2190236090c5a58b87161a0cdc10b85048433046c1218bdb1372245c12389b703732d2c0fd8037062906865a183c682372f6c4dc8841107620fc41e828f136e0a644de829f116a28444df83a3055e245c55f82b907960a7419386630cb6197c4e18631151e2a5c2f28c3708020aec155822109da08ac11284ef12ce0a14144806103720864195811b08360ab43c6861903410aee14789b7055e2be448b42b997b6147c4dc42af853226f414789b7142226fc14f89a111690aae5ed867b13710a6614c829f851e31444db4299916a0a644df8ba1122e2f6c4dc829b98e62c0a14cc28f142226da14bc55b07d20fe2147cbdb13720a5c111828e852f0a3c14b8299137a0edc2928841107a0eba14cc2970a4a015c5ed89b9007a0e2c14c89c50a3a024c4b38677091e048c08b86a4853315ec32489c2852f00945ed89b9137e147c14b8caf13790a5e5ed89b9137e147c660896700ae2e8448b80dd1a622ada147cb7f116909ae2ab8cf284cb156416b82a8842f0c643454215961a2ccc233826a83ef0ffc1cc8395093207dc33c84750a16144c62f887506e107de1ff83950caa198428441cb893635a20ccc42f18a904f62608ce0810b0e2c042402f827a00ba096c02105f617c4303812181c6005a076c021022e05445f18b72810b02f4553402f825a214c0cc8865005e03b441a8037010a20ac0568c64810b04b4429803716fe205c0428863007a0482042c085039620d2042c12d010a214a0e5c12d10a6072c01b8af68397072c5bf8817007620ac09688530022048614d829702420884109824317e1021601b808483e70eec05d83e0839704b44298033010a072a0ccc12d1422214a096cb7f033204b20cec59f0d5a1f720ccc38b0332218c1db819d0196073e1bc8011110506760cc886307160aec10082af04660edc092853f055e06720ccc38b0576))))) (q (q (q (ReplayFast.packedGroup 6 0x1dc125807d14b2000458e80f080d330f464f404391022892004c00506de2dfc0218009144e23340108099141a00b403e84bd00fe05a468f8000801300141d18029008a002431540458a32146c570805080872dfc002804300ee2332021c0050052060c004c24b055a0002002c0050012091c09b404185fe01fa004c0050a3e327c32e865f16ca1794004861516fe0ab44678249156500260e88b7f05350016002828f06de0104023815b06ae01a45bf80091ade08b2004c0471012203428f83a307fe12646a281f707a2002402280430cba198c32d86270d06199c54b85dd06e2136c15681b1112a11e42d08347048a051413884750baa175c21984310aa214da0d8c239113d056e28f8047007a08d413b8a851a8a12c41fd815b15ea08e44b2415b84722452002c28f06de010402383a3000a06c4418883316fe226c01e82350b622a146a284b10bc224444b08963152e0f04291830b06ea0e7c27e84d9087e163c6134005808e0e8c25283c90cba196c32f866b151e17942d8851f0cf6001411684a500d22c1c1e083f3073e10a422181a1089a22342c1815b042500160fb800480d32dfc4454005874612941e4865b06c60014034421384262252147c36f0082011c28f828f126e0d5c4838b7f112200f46a2893915ea0fec5bc8bb51a310a3e023851f0746333c32f85e516fe0a3a14dc88111a9060e1d18182851f18544484277874616c45da8c3684ab05d458e867e845328fc4778b1d139d011e02381c50451011e1b7802d008e2e6c5bd8b77059108a6023836f00f60854020420384f60b22023c07b06de011c01a808d037f00d412f8bbf06da2ab4282812b16f9065e0b680c882fb12b4016410982fa15d2046c17d011902ae0568a9e80eb0c641474069874601a2023c047008201d41d1802d078a2dfc06a82290156266c32d8a8f178a02ac1d1899b0cbe17945bf8b63111502ae4888203128501d61e28c15049a06fa023c02d008e12b402080ab00ea042411683c517b62dfc59980dd164e065a116cb7f1139011e02080ab00ea25845ed81b1006e0c9c023407580ea08b20cbc4cf032d08b61e2802d045a3054599847f099e23f459383ff024604543a1422d97b608b428f864914b108b623f827680df0bb4094404791360e3c023822d06d601bc12a854f165102ae0208033005a02ac084802d095a0f041d18b7f16660fc44cd865d0cd634bc44681bb88860e7a084c02d008200cc0dd80ab97b606c45bf8cad1135019e26e893880830b44016806702120a6c259804106022dfc055410996fe042444840ab97b6224a033c2d100ce00b405582eb062a2f6c4a2867316fe224a18ac4b30a3e2c2c32f86650bca18942d88b7f06290bfe21e82fe862b0ab40bb889485ff05ec1af42eb81560f142598d6f16fe048c06a888b0056045431a86a90bca12ec32f8d6d122902ae4838bdb1262147c6b789391a8a00f45bf889080d700d4055806b01110426011810885a3099c03342c9878a183a101c51f040619ea14dc02502132e944a5810884ef32e45b1426784be099a0fcc1f900a20d240004267806a2ec46034235973e147c65c420785a20a8a101ca8f0cb62c2a033cbdb00cd0426259863507a216542f04067805a019c03a8b7f00ce0f1406e84ad0746042439383f30406225412e812304ae045426a86a88407266c32e866b02ce0c5c164889f0b06081a084c1091121071e15083f3038d076e150800280eb00b41d1899b0cba19ac03a41c7822a000a0bbc3451a7901d625681c880cf019c49b894303622dfc362889a80cf2dfc1e280350ede0da41f884b303b609b4046825702ee048c26a806700ea0f4428c81c709fe046418e40758cba197c30285e5196e22f4015854480cf235403a803d00ce0f420edc1db155a12cc28c852307320f441ae865f0bca080c65b88e0840716c44758345048a097c3d241db896623545128075145a046458583450cca189438681da83f30d140fc41f581b62a7a0e3c51f11c106c628f894280eb147c512402d805a01d45bf88c283071264573402d97b600b207ec5670ac613da016c02d00ea2dfc07e41378a3e35c207ec3a31182082c28f85f6817f0bac13b823c805b00b403a8b7f111d00b605f802d01fa2a7a05fc0fd017e01d446188a3006a0d5c54e88c081fb2f6c07e40ff893e0a7457f83cc81fb02fc1e280c681cf07d411f40bf826e039a035c38f008e01ac0d880ff01fa08d405f40e797a201d4055825f006a301c0738bb1118d039e03a88c1180e051c01a836d0a0a0fc42c184a510e631c203acbdb038e060c01e826705360bfc49280750a360144685831480eb0bfc4928075004a00f41b1856f16d621c4334865f040617942ef80e700b50bfe01a85870002080402b83c50ede048c1fb86490542045c0e08a090d3e10dc34780da8537060c13385b10bca197c6384267838e060c13389f30536249401082ff141a00040b48b8a853708544f942678306074601e851f03a107364408924838f060c0e381cd0046039625280e4839b24b4503802104161ce20e3c183038e00941e282670a3e0cac072c11701c9072612f876f07e2301c28281471611071e0c181cd04ce07240e34267807a0746033856e839b00cc4fd41c78a3e27ca0c1cbdb030506d60c881b5175a046a0c1c18313ee280c0e38ae31251) (ReplayFast.packedGroup 6 0x2f6c076806311c2326c02082fa81e32f6c076800511ba018c5dc88e081db03b413380f081cf00d42c3825f02e20e7c5df873f01cd03c60768bdb00c600145d08a4c81db026407880ed17b6066c002893f074e00840028d6f149e126457382ad03a1010602081b0833734840a6c02f06a903c65ed806301da250c0028a4d19ce0fc41d38021022e0534503819b13ae03c41cc40ed97b603b4164819e83530e0c0498bfc833f2f6c0318005149a2e84076c0ed078a2f6c06b819f121200140e6898e833f02640d580ed078a2f6c00280d7033e077c52783c3073e10f40d489d283bf0f1406b81cd8706339c11c80510a360084258853b0dce090c2308504833f2f6c4a28931004a20b4002893f005e0e0c6738499022e1b9c1308463033e05cc48c41ab81da2f6c0d580051772263a0d5cbdb01da026400281ab1772288415681b104b106ae5dc893e81db2f6c0318943132603b404c8993007628940fe8001032f28c418d40ed928603b44eb417387060a9c1b28bdf06d20fdc0098bf6824f126447e410f83820a8439041058fda0dac39e40c99606044c17940c5877e34845fe40958e821c74288873c80f315a41be405f81c6054c150805e80c72f6c0318079006a001414a88dc80f32f6c03188930c86238c2528079033222da03cc005176e2372031cbdb00c6025403c8005018a049c4e940c59626041203cc005110224fa031cbdb012a2e841e280630706037403c80c50755018e0b9844b17420e0c11384e118fe0efc0278d21005e339c09583e707f2321c2af80630192352420282c7021e0c8a064c449073d018e03180c882e70e0c63f81ab032e00040b98b1d15de33220cdc383035631fc14a8ce7002604ac1f3832106920a641df804f17ce06ac1e284fd0a46014414d833f01ee2c140ef832481ef102426682b5066603da062c44b078a03120b8c0350f3a097c1cf8bbf155d01e61e280dd089601e426781230d5204640e640c5895a0caa04acbdb018a02540b8812712d105c61e28170812b2204062890880172a3c0cd800b069e02521a9c38319ce0c8427c433d8b1e13fa176c1271239095e14584fe820b041401640a180320282108cd2f1846298a005c42b001507fe12e825683fb084412e807705da08fc00d81fd03fe09e4161833d1a9e16642824317894a0c5a177c3bd0ad50af625582bc84ab092431641ad897a06b460f82ef04a90d465eb84fc858f0d4c1a882c68307124c0c143c7805232d20dac1b517e50e8e1ff84768733038c601437d8ace0df218cc34506310e4656f860119a10bae24982ea859b12641664373844620da1b8cb8d01450dae20d87e286c733ac32b85eb15410d7e0bb802717b2187a1adcbeb06510d66617812086af116420b432782be1c0a18fc4f1072213e216cc4a505990a465a9862f02ed07b601e8b6e81d703ac2d68b7f064e2f6c0f685a109fa166c148849b0ff21d2428e811711bd0a462d682e9050a0b6459e835a83db16b453d8bdb0b5a0c9c5bf80eb0b421fe428e831f11be10ac28082430396292c5d08c9d128103ae2d684fd06ae134c2bb851b0b421be40f381ed0f021d2c148846101d61fc21abc51b0b5a13f42bb849f0b421fe21aac28d18350d266438ce6864f15dc27e431f8a3a294a18ec5a30afa0e7a18cc1131a510c5e0ac8c9a862b001446e430d86362ad414e4307844609da107c029041d0bce600800285b72f24566823c85af0dcc4464285863e0bcc14285d10b82200a142c2f3063e1f5c2dc87d2836b2e1c14282da836706cc0da42d385ae0b4a03ac07516a90a361c1828c809b0d6402643058fbe1ad43f64303805a284a13fc27f060617242e786fa86071b842e186e28603174c2e686e0857b124c4b2407980f2128469a428186020a042e785bf0df90a0e5a480c085031bd42dd86f884ff1bdc37a85c70dbd06760ce88ee84fb1c143b887768123024418687ab060a1ee207ac0f50eea1d6413e875e81eb03d4140827f0ead03d63a982830eb902463bc876b06061d8a02ac6ff01ea0c1c370404b8096024402a878281ef03dc15e87fb0b6a1f32180c6df0dc216dc37242f3863e2b243fb85bb0f9506760b4816d12c505562cf819d0a9605542e187da85d712844634271848a0d1c290827085a316642a6417184be05c214dc4b100a105c655d8c0702e2036a14bc4ad1a710a462d684cc814b013c0528be701b90a3e5138249001d09de1a38271893e2c0212cc11718dd08d61fd8474845b090c2c184528427091c64e420f848e0bea0fdc115084107e60d88981049225fa0fbc1b1144a092451641d1836228841248a28801b0a840b4800c8363092c1238000830710ac0b681a0801b003407c415b87fe1d920a2c1c10abe165c237401781c6005a0a0c0c103f234fc5024137852e13f2072c649128902e61248140800b001404ccb5f006e07ec12c8c25041d01f61f6840680ef0974652404781c6054c07c40098a4e094c004404384c6312a004c0b90fc22fbc13a8019052202841aa850303560bca002cbdb0009000e1508169000500160238005001224c4021894316fe224c01280e48087011c5bf8893007a01145bc85e50cbe0f44258823900a10026002800900862dfc004800506de00a403e8077005901f61d184b3079219745b28b410132238203bc8810052011c47089a1141a)) (q (ReplayFast.packedGroup 6 0x2bc0388ced157e141c1c781df014a33740a64071920a09e41c58a11124614945bf888f02460d9466e811707ee249468d810f124d01261c58231019e14cc54c807100920b8427c40e581ca224a057c267015d077646b88d11abe2362057c041098e2dfc1d080af111607744898649121a0edc1c38b25058e24520eec1dd177224320eec3b9086e045c01184c7075a00f45bc85e30bc2181454b8c3707f6121c624848503ba240c5ae8ae907e20d0434c8269121502be06884c7059202bc16683b7070e2c9466e8945058e0142166ccdd01cb039449f40af81a22ee466e803b127e1a3405742c9898e224c671889d057a225c1db8387164a227c163c5a109360c743f542bd9a4619ea141c945150a24e2002c005050505060028140854f001439d429b800a35320dbc005036d0a66002881c852f001440f40c1800a0302149c00510990a46002884e851f001444c4279800a24aa13bc005123d09c6002895e84c300144434259800a294a11fc00510cd08a6002895a842f001453c420f800a2572101c00514f907ee0028a1883f3001447c41f7800a29520efc005140907460028a1a839b001450b41c9800a25ba0e3c005139506f600289ec836300144f541ab800a22ea0d0c00513cd067e00289d4833b0014539419b800a23c20c6c0051465060e002895282fb00145384173800a292a0b8c005110905b60028a7482b3001447b4153800a23ea0a6c0051189049e00288de823f001451d40ff800a288a07bc005147903c600288d281db00144fc40c5800a28e2056c005126902ae0028940814b00144bc409b800a26b203cc005130901a600289aa80cb00144d14063800a22b202fc005121d014e00289ae809700144c84041800a2dfc44c811700462f6c002890f00762504167805a805b0ffc24d8292803b045c02f401582ce071a005c3f303f500165bf8005002a002c016801d04ce23ca00ec02d003a0102016c015001600b404c88d0805b0054005889715c6010200ac02d04ce0052016c041002a002c04c802d000a014c49982ad0095014e1118005055a08e4025894912b209c44ab404b8a3e0e9c002827b03a2047a016cd6f055a333428f83a7000a09ec48681f9023d005604c8041002a002c28f8005006a007451a8223150a32044d280ab0059007628f8c9f0cba19ac25281c8802b0264005801d0082147c002801512aa24cc4ab8373079d005628f83c50c9a001400a8a35042e28da00ec4730082002c00e804b15be2a3c32d800519e22552025cadf0bf62d94139851f000a09ec04d8b0317160e4451a81d1049205640be84ab03fe08a200ec0410a3e0e9c002800b003a269448682d913050076020800b07820e7c221801d000a0bb44aa401d8a3e0e9c0028021002a272418b8a34802b0e9c28f8247023d002e052800b00c62b9400e8015014a002c020851f009609cc5dc83a700820a541c18ce700220a9c11c8bdf055a0fdc03c854d0b16141412180531122227444a80ad09320a44034888e80a7019402988d6815b03c444e406982ea05ca029c04100a6019444f80ff112901960328c5e80a72274007830d1201012e5dc83a70082229445882cd1115002e5d08ae5002a029402580ad024e0104029800b115e226c10788d4801702941d38015194e01a4445888f00162272056c015014a012c0208053015a22bc44d88d501da083a056c0150096014c05283a70082005425280690cba19ac653888b113a31140b680ad1129012e029804a80d33344020404b87060ef414a801106f2100c1a48ce706420e7c0a685050902148c12e804b00d102965d08015003a34841aa83bf073e013c020827b078a0e0c6738c7f02560c841f38c87055613f428280a90a32148c19f825d00d2012c07680f680972edc23d803f031a012a034c89f00d223fa049c11d030e1a6a031c203008100565d0801480a7147c020401580823334031801d008209ec12e809307060a546738011002a2f7c156850500f208ec11f859902e20cdc085805304f1024e12e83bd07060e7c0498bdf05de141421f82d080c70294031801d008203140a9891312162b9428f89070472088c12282771229054e13d802115ca07e463a40a59772018e031801d008202645ef851f0082054c1d38ce707e20294489890b03062442052c3a707060a54008807919ce0fc402083bf18fe05c41cf83e7064213f4282852304860c74052894d12c624dc1838960814b10a463f83bf008209ec1e282bd034200fc0ce80f70149054e14a801f02a631d20b8c55b077e31fc1cf857907ce1114224415384f6091c0fb8643051d018e1de81bb00c50246291833c80c70ef4020827b078a0534291839f07060a54673843f0022063401f80630d76120c240847b01ae2b741fc855f190e155c282804b046e0244477414d877a0e7c67384fd087e321a093c2eb052e23f2078c895111a039c62c40ad8a3e0f3c32d8a8f04e606f418482d6808b0efc056804481db1294093400b8016196a073c8b902a62232031c37f09ce0de2022c6950d1101065ed80ed062a03b45ed806311c20104022802f10320efc073404597b603b4020806305922382020cbdb01da010400288dd1032018c0a688e080832f6c076800511ba2b945ed80ed114e224c46680f111c6011424c8040808b03b45ed8063008a2382020c0290752) (ReplayFast.packedGroup 6 0x45c15080c281f704b40d040d987e203aa047cb7f03f100de07d87010e9a04340ea87110f16074c3a8400d899e1aa424e84a9042d001624e84b5040500065bf800501b200340a68ced011e2f6c06c8037000103660df8ced01b105de0bb8d0d002906fe06c803517b600140478b7f03e9036604780d9000a2f6c0df83b9058d06fe06c8bdb000a023c0c9c52516fe0e2c16382cd01a60edc27e82d107ca0e2426885d9063d04fe013815d1969036e01881be81b300345ed8005011e036c13980d916fe0a3c091811502ba1a6c04c80f1048e1a7412e80c10456063a06dcbdb001a02465bf812680bb11ec28a403b877206ea006c00d006a220c01d400d80760174006808f1422024202ec03b19da2f6c08c808f00ae0014069805d0077003401d4037806e06d201dccdd00ae2f6c047800501b62f44055400d801a00ea02ec38b182500ee01d8bdb000a017465f81de80bb01740108bdb076a04645d2839314ce178c13782730322064c5b2819f15f607745c380fe80bb0174006cbab00f6023c006405d97b600141da805d03be09cc105813e80bb2f6c1da811900ba0e4c139825883e30e041b284590a290776060829b18c106fe1c083688287050c39e874707ae1aaa0a1c5190d4a0f541ec86a8821319c458f408d806a023404b40f98c0e03aa002c0050212025c00240ed8242071a002c1c5011e0012075c02313bd002e254800a812f099c0df407387020af201cc47301d500365088000800b0264000c09100e600340028001012e03b42928b7f17b600e427e8aa508561244116403980722822076cb7f118e2f6c08b82e1140d025e4fd86a113f902460068073000a00041c58b7f111e149444182cd0022048c08b8097076e34440778379058e134408583530516024204bc92f12522c9c38b4073800a0ee4006803f97b60b1a006c00d000a0004039803f012e2dfc07c80390d422dfc1c58883059a149400880ed150a091c01488f30cf617ec5b2831b010623ac0fe807e8073091c139838b076a2fd409f85ed151e0ff433d803911ea0b3429283b706f213f41f3834881f303e4350838b11aa00ec0108adf110614942fe80110bca18dc6758117146a01641db837904420d4a07cc273076a235c09f80df84862a9204bc00500020034039803f16fe037c35088e10c92025c52640df94b2238c5f28a4f012f0edc1668525026e0e7a01fc097071633d406f8883059a1494008803f01db0edc1bd837901cb13845a68353056a08ca01fc067059a04ac29287c101ca2c9c2158491007e168c5428897113e0ffc28e8d66807f0b341f8852504e60e2c26584fd0a02160c2c98c8707fa17ec3358451028e00fc1f582370f510396542889c81bf33d41c58883059a149400880e5076e3444077837901be0c740f883e7064201441a4815481bf132c59a409780ce0ed44988939085612445bf889115be17f42ff86370cf233ac49983b70702220c5d4801109960de41a6823480e70834002400d80020014296838b059a14d427e8bb30256098c5dd4007871a0ebc29a80730a6608c413584f8800b00041da81dd01da073413c816b000a001c0ef80d9048e09740fe86b2800f0ed400081dd01da001413c81cd07e600a41278b7f029a0354091803b022e30ec061869d0be2081466a4005839a0fcc13c816b00520a4c14880c1000a063c12582a10bea17b42f88c9d0c521904547860703f600340ed804701f2044408d80df000e110c0a18b0505ca0644189830f012e161416541dd800207745ed8b7f01ae2dfc01382bb02d60fcc61d86a10bda17c4547860705da0bbc1798c3b0bda2a3c5bf8127048e19ec12e819b07061b1a179cadf024207dc58e819e85df03040ed82a1022e03e467c812685db03fc56f80f08577031412c8a8502b109a60fc8b1d035507760568bdb16fe09a40554005800a19f406041db800a076c060400185da2f6c03881dd05de00ec0cb811705c20aec00042ef83ba0bb45ed8b7f05e6131c1c58525171e1b041db8cdd144e192451041dd80e20bb45ed8b7f03ba0bbc179c0d305a10bbe26382bb071614941668b8f09fa1b041fb83f5076e119c2c885770382101c177800f11ce357c47742ef82d2345a0eec38b117e131c29282cd0d620f7427e83f5076e1644203857703b90bb65ed8b7f00e20bb401d82ef032e0a72177ccdd01fd0bb6078812704e608ac14ec2ad018108ae18d85f50c6208e40a9851d0539000e18d85f10c0e08ac00142eb898e322a16cc2a10be2181c023417982f2030416c832685c3009401d822317f50b660e0855d0abe34aa16bc7190e2a0bf438940af976e047a033c067015d0b1e5bf838b01a6328215ec3b706f60d0c0088c8e80cf0b1c508806685070c743f7410f898a3592033c2c7021e07145bf8bdb01a6019c483888b0a4a34441f7890d0ce6244a033c1c517b6034c15e81190a4a34441f78067004a0a0a168c52507160b42141c39705050af644985251a220fbc44b82bd11390b461f282cf859a118427e42cd87160d92033c06712650b2626f8be8858f043c02f8bdb01560b1c164828f15be17f42f28ae516c6060a164cc51058f02ac02f80ad16fe0a3c01d8adf023200941118bf884d32a14147410f80e2043c67681cd00d22e6412c8b7f19ba0562087c071015f24445bf889b19ba250c5f0822880e3))) (q (q (ReplayFast.packedGroup 6 0x4be02080e501a5036e06d80408113022406082ad001902265ed8b7f001a04bc0788063024e08541478d6f02c602240fc415f9a4205c2097c00d16fe2f6c097806304020bd40e281271ade07e408a812302f2057c044828e825f2f6c0d5806305ea35bc0fc8195025e066a0cac1ab00c635bc0fc819500c60efc1cf8d6f03f2049c14b8299038a2f7c5f482390292054c269835d055606fa064c24b0191064661f80c080030004153418f800224120c5c001132505f600088a682ef0004450416f800225b20b5c0010391059e000899c82b30004486414b800222aa09ec001134904ee00088ae82730004454413580022292099c001114504c6000888a825b000448a41218002242208dc001136504460008912821b00044cc4105800225ea052c0010149040e00089a681ff00044ca40fb800225f204dc001013503ce00088b081db00044d840c7800226d2062c00112ed030e00089a880f3000403c40bf8002241a05ac00112e902b6000898a814f00044c1409f8002261a046c0011165022e000898880d30004034406580020192031c00100c5014e0008052809700040254089849212741af40818f921cc420e87c680ef12a408a802b07e6084203ac44b001b0004006406f860a04143f6873d083e1f9c593847d08f60e7a035c40d0206101c59382b50a7a15cc1824047863a1fd2003c001008e01ac003899303c20962003c06b000202d40348007009101ae000804711c222bc0428158803300645f7404796fe0004457815900d6147447f833519da0e2c50888c71136235408a8003008e23aa035c06b010200040ac88af07762084411839f0132235403a889b00de231c04485f50be618c43208623050e09bc03b8525008e23ac6aa808b117a076408388fc811713f42c1858f062211141728b1a811304fc4634077800201bc04c88d5115e056403a889b00520eec1cf84290112097403b823b047a22f431c801905ca020c05485ed03222a340984089800201bc463827b115e056403a889b07760e7c1ae8d550a4a1dd40c5813502720224054406f800222bc0ac807511360eec1cf80bb00de0974475825504de029c544813b01130064120408180d6000404088eb02b222bc12e804700de23fc05d834b118d02060008159115e0d1c1a288ff066a231a03ac0b104be01be29286ca80d72dfc121806f00d6226a037c24701322352035c00102b2052c457406196b2307a02fc52507720e2c08682c6808f14a4023405b8a3a349a023c25d190501162728a9309ad010e16982a509f900ce0c0859b027a2ea200ec3530692095a00bc0d10a5a010a006cbdb001a01a400b801d011a029401a804b076600ca00ec00d002e023401a804b003a031c680401d814a01a40608189003a2c3403c4033818200740da8078803b12a40bb4017801a01a402f816b07e62dfc0318117008d00365ed8017003a00340358159039a00340198075018100ce12c8345023200cc12f80c5048a088c03085e90c620202006cb7f039a0454114815d04b2048c006808a803b005c00e400d81ba0224037800c803b2dfc02d81df02c20fcc2548045024e008c00e80350766067c2178358803b077c05581650952049c06e8119170217c42f985e50c4618d400e405b96fe016c0228075822a048c12e807507820e7c221843f011200d45df83f90edd022606e809280eb003412e8c0704b6316c05f85050b1a1dbc5b48075073e027c11e400d81ba003202dc04500b609e4136803501120ecc0a6811b024218242f38ba10c2a0c0a02dc20b172632742f681fb151a06cc5bf807b029a03740f686890605011602d8045012e02aa02dcb7f00b603040b38115012e022e06e81d28103088c5ea828880b7011404b8278808b030403d818f036e2dfc06e81230d36045408b814c803b05cc6a381d6802f007400b8045011608a2022cb7f02b2096408b8021008a05f401e805b0bc62d940dc8367018a01fc65a4045877e0974022839e804f19241074017803a009c0dc808b01562dfc14780ad0446022c1b3801704ed011e1718c3a804f00740dc801d004e0244023816b07e610bc09086070cda113c25381ff00a1011e1b3819e804f007417a8b7f038a009c02380f1048e0fcc0b58b93193a17b42f885f3151a181c3378269085e038c0998bad08aa03cc19782e702220a7c0d24047825a0d9c12e81c7048e32745f281bd01f61a3c022cce70a0a0fa41a4401d8132011c00e8bd30159007602280c116fe0204114825902b205f45898223007a00740d84081808a2dfc0408097051d02065e980ab0306088c08b83f315422cec0ed404581020114056408181020114114408196fe0204022828e81030094060804501560914111811707e60a840ed860b0c1218a42f38b110411011e0408b7f008e03140788be50319011e0608b7f008e05640be80af807a065a023c0290182092c5bf86bd0be2181c05783f30542327402381f903560f040dd40af81860302040c0c116fe075406280ff01e205bc12480810be2181c0768c9d015d07560608b7f049607740ea815903562edc64e808e83bb00a40608b7f03aa056435e83f305b1075606081170706000a0e9c0c1031e0d1435c8b3f0d3506fe251834b0f15043626086b081cb220c0088a11071614941668b7f076e03bc1bd83790c96130407240c387e6) (ReplayFast.packedGroup 6 0x2640784009801200a401b8089005a01340478299052e00d4147800d00b208040238523009e168424d82ad018205a4150834700ba018c0358d3b15b21ef2035c04d0f661edc0f38bc9159a16a4158809680c7080401b800d011200b40268035051e00240238523011e013c01482ad01820d1c1328385040e0a8c0e082d519ce0ad429e819b081e0ffc040405d80ba05141038cd705aa0a3403e827c80bb1da469d8760808f013404781010402030427e8169054216442bb8d15009e00e42d084650ed1002601b8089005a002402c403797b6007200cc0bd00322a6a00fc5a109361e9a00ec037003e14941c383b7008e00740f9864b01e61a8409d401d808e007c6888035003a034a023c01f01de0e1c6888035009a036c0694037803e03bc1c38035001631fc02e8035003e0e1c005822709be14940f9880b01de00dc1db8047070e089c26f8c7f0a4a14541f6830b06a1011e01a880b17d2134201bc2c5056e0b0c2a0856301c1007e0238525059e00dc0238017005a123c2928883059a007c0ae83f1000e2d042f9866f0142115a023c0170a4a01b201bc03500160eec5c78035112e018c44e83ff005200dc023889b001602ec01684d1059a048c08a8b2702c21c2419882ae80c700a401b8035001602ec016852500c60f5c25f889f06961474037806b09f901be29287c480d70ddc0f585db00dd018e01a80430015011e01a800b01761494023889d097202fa023c035001602ec29280bf006a002c1dd83d7098a227c28e85a1008d00de0888017006a017c0c94029824e00a400b802c805305f40938063003a238c1dd849d005223846188036805300d44498099119a00a403188e302ca0fcc0844063824e05f41dd8c290076238445b809900ee233202ccb7f00c501361068075009a0164005806b00550166042808d00b20134035822500950216046843700b20134234859d0a2e0fc40a3817500d62dfc031816b018200840ab80e301090236026806900d7041c02cc04d00b20834034802b009a002c5bf80631772145c5c38065018202bc03c4059841a09bc026806900562f6c0268b7f00c6002c01080530096035c28b81ad018205ac0ab85f50c62147405c404d80d601341e08059098614bc17c408581f217c2035c3c100b330a4006405196fe0352012c08d147e01ac4808023018e080c06f8a1f022602140288223004a29dc01e80590bc62d94676813f12c900960638203010a01441c580df143e023451f806b1202009455f8964804b05741e385f10bca181c01283f11839037e1018129018d0236508820280d7080c0f080c6809f2dfc0a9404387762e3a01bc8e3076222dc1d188dc803b0eec00b802d006a013c1c0833918fe0074021852d0a5207c460e83f707ea306c319840918620aac22f845d056a0ddc05482a9006e0c8c07388b91129010e1c081f10ced00761c08c7f183a149427e855b0215005e094801701e62aac01a805e802f11cc00b812900860e741db814b003a04ec26381751a1e11ac2ce8577164e0ffc3f9808c803b04a400e40438252005c1cf843d0276007603580df1939005e094801708e601ac09c816917b6007409d852507160b3450880e5008604d427e814b164e2b84150858b065a056a00ec06b002e04e45ed817d049232740354017803a048400b817d157a04ea00bc473077602ec19a8d1106e2001c00b831d0736131c2968d5f00a10486094806b02ee12440cc40178176344446e8275002d0076090812f000e068c00e412f898e2b5200ec01d006a084c00541218a4a04a4090844b026e0b32094c525071607ca090c1010275033e0948251064902fe13d802d011201b61c5867707ca0124069406b809204c2016c14d0716053409983bb194202fc09088c900da232c2d0806b005a230a05fc14d00da0f6c067406d829a04cc1dd8529017e0f841ee888f098a01b446340cf9196033c09088c90b42053409983bb050501ae09088c90266053468880ef0a4a02c4447806d118e131446585a100d504860a68133025e02c44478121118e10dc0d1412f829a04bc4478121034e231a097cac504b6053401d8189034e0532090c06d024104b62948b0e82430534099811187760e2c650406d829a04cc05e88c104160484099814d0776044446584a700d9048664e88c88223041c0a6406d80da315206dc05d18fd01ae0a6813307760f7406785ad1026204423984d1008e230c1648226808f11cc1b783ff00d6011a067c14d02660eec28e8645118102fe1dd80b107c102862c184fc812f356c12081af014100d601a82f5012d00d60248035017e09b420c8d010162003205fc0350092053c0604087878215aa033c1df024e07dc5ce8172809333b4020c075005701a4283806916fe183a012c02b0446044c2bf8b44803b284409a400b80162844020400b80162dfc098400b804a0444033842b00820e2c00e815907fe02fc01e8d190396195432b812d0cb217ac024800b031d01260208535173e0482012c02500be0102012c087008200940248130804b021c0c78041077200740ac80bf004a0e2c299810707c2033c2f08a9719621364299838b059a05fc278822f05ed021e02080d1010e0102067c041019e18d4098401d803a112c033401d80820e0406d83b7025e14cc0f28295059a00441bc83e7003904be0978d110081)) (q (ReplayFast.packedGroup 6 0xc0400b802480770044247846504fe0c640e8400f800608e402084eb0706138c00782bf0b4a017c2d4400f806a004426c8a8309c6014c0078155050a119407a829b018200441a3803b00b6083a007c0c104e2013c028816d02d20eb4007404189b2137c280800b15c2090c001864d006a03040208271009e01640b6404180162b842a185a309d6152426f84fd0a02090c001803500820114060864d002213641a38009080e012402b820f033a01660b4800f801e0dd202bc03908c207bc00885a10a3a1fc43a584150fe90126008828508c22ccc1b0822300b6047a022c011006601540fd805b03a101060e28089006600c41408271181605b201fc2ab009100ee001800b001900de04482788063015c020402f80ae048a014c057005100261c78008805700c4004401d803a002200ac0450029008e026808e8023000c0068003002200dc026803b00b200fc01780150c9200aa00ac00717f90046001800d0006022402b81c50246008c0e280030112015c032804100220574089869b001600ec23180148047000c04481c500ae002c0118ce700b901965d08003001602240118057038a017200ccb7f0012013400c820e8003033c000406382be0002030c1a30001017e043800080bb2f6c033405997b6024202acbdb0281014e5ed839480a32f6c0a8404b82920002024c0a30001011e6078000808b348400040439a820002020cbdb01b900fe5ed823e80772f6c0fb403797b6077a019cbdb06b900ae5ed817280532f6c119401d81660002008cbdb0155001e1df80008007000401480bb19ea0eec1c5888306ca004400380a90006041c592852f025615840918009022e0252001c00107160d9444180110776001c0548003192633d401480bb0056007409183570345007617b8c31003900ae00083bb000600a405d838b09a22ea200fcb4d082d000e00080290162338c001400780020e2c01483bb013a001c592801f198a15ac19f401f80020eec1c5800706ca33a4000801f005600a405d8cf502460e2c1b28b270cee011420b402b80020eec1c58007164a0d94541802b024a00cc159821b05ee13da019c38b000e0d945088cf500662f6c15b823301f900ce00083f707762e5200fc0010716001c1dd8c7f019606a2003c00117b60e2c1b28a11005202ec67a8389000e00cc1ed84d1006e2a0c10f8c7f003e0c8415a823309f100de5ed84f509e2086c2b882328067010c000402b89ea13c416f82f680530444000401f80020e0460e8b4d18fd007615a8c208033072c1384017893a074200ac49d0d51003e66c8650801735bc00040078002000c0588ac50002013400180b10076096c0c44003809a002c0018117000d002e67a81228007000c026803b0125000e000804d0076061c08e80b70012048c08b8002800f33d4004400387161c1a000cb7f00320054000800f01da001c0248057022e002c324813d0702284404f800302ce0e041db852519ce220c008807306f213841a98b4d056a35841194015802e01ec000801d076e005401f401d802a00745bf802901f6007c062402996fe0024014803d009223a4005402996fe0054091800902320074014815d002d00a60008a11014e040c1c5800911060d9455f801307e2002c28680c902de043410c817b021e169c19d80c2802f012400540158052005c00080151422029a00ac001098e071400e8b7f076e0e040048c1d14222c940158015006e02b2014c017006600a201bc117093616842b286330e9100ce15c800080570e041db81ce805307140388001098e0e2c5bf8033006e043408b8002802f071403880170002007401480ff1422022c1238b7f03da0022014c01f019a000200bc0010a66005c000401f8c92002200ecce300032dfc00c800f00d201645bf809b00820074000802900a616845ed80d7022e007c24d802b04a20182015c6f30d5e118413581ef00a900a60078069044a003c0348591003a1324687801f8082012c0b580e3001601fc00083f10136016407586490c1201942f983c715ca01e2000c02b001e01a400e80410016026c59980790002070c060824b04a6089416d801f00a5000601582530136003c034801d0992014c2d0800100b2045c023805100510006020800b001e01a4000816903210146264818103c607a423280c10e36094416b402980521d6a023cb3300f200ac020800b001e01a41258abd018100ae015804b0082002c0078069005b092414e402b8082002c04d8059160617b454b8ceb19ce0192014c31d0aee357200ec00f00d20294020801d00962dfc028809b00b2044c091849d0d520894269401d80820294005809b00b2007406082491672322200ec00f00d20bfc02080a500b2002c010809b0d0205aa007cb7f001d006600780190056002c0348009004201340528af10be2179431a8bb900c900665f083b9009a003c00480490a4a034c09683ef07c6046c0c58105091e14741a5811902861b6c63e83a4802b022c02680b4801f003c0248018801f0124005800917ca0124007801500ca2f6c02f40158092112c006804d1a222f84069400f8092026c0818d11001e0344072400f8136344407780090016008422580fb09a2034c5a0824d0be2022c3038531002a003a00cc6a10015005e1c582ea801302640048017005a022409a83bb0032007200bc009002e) (q (ReplayFast.packedGroup 4 0x7ec24d81d0800f0004292800900220134092800f0032001c02180470026006c1b4836d09ce135c1788a42800f00042928035000e008403f801d034200540718083002e17c41f880f8803b00d4003807f0002149401e864916f206f42f180e30c0a036400b401980c619241304017806a001c59982ad018209240198223031a192408f4015802200d40168006801300ac0048368800f00540008525006e013400e80170306001c025803f073d005e00a80010a4a148c02780370046168400e804d00320ffc21a82770086011c5778bc90dd900560008525001e002c0138182801f000409280148003040427e800f0bb60002007c003018200d4007859100020ba42e5800b17ba007c0278271002e03dc08b816908ce1c0a00fc01100720d1c08f851d0f61003e2c8845b08c2002c0078061002f0094027864919ce05b2007c45b00c2165c2c8845b08ca118400880c1068e2ccc0e080011a0e0b04074400180160004007802b06d1003e00084f900022d7c1b284fd09e2118410e8029056a0b7400f4001801e000c01a80c115c200040268009006a00441c184f30442005c124803382d20d6a00bc20f06c6060a000c00900aa00cc00880310dbe000428e8270800300c402a80330dbe0304008829b04920ca435c85f3030a188c01d86dd0002) (ReplayFast.packedGroup 0 0x1800d0006002401a8007005e000408b80310a46002c26986a9000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19088 : (runProg 6 (evenMask 217) (s19088,get4 s19088 0) p19088).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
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
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h8 h10 h36 h38 h44 h54 h55 h74 h85 h98 h108 h116 h118 h119
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u118 (R u101 (R u98 Z1937 98) 101) 118)
  have u114 := (R u118 (R u116 (R u98 Z2579 98) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u118 (R u101 (R u85 Z2736 85) 101) 118)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s19088 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5869,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z883,Z7423,Z883,Z883⟩,(R u44 Z2179 44),Z3390⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z6530,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,Z1210,Z2420,Z3823⟩,⟨⟨(R u91 Z546 91),Z6877,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1506,(R u118 (R (R (R Z2802 u102 102) u114 114) u117 117) 118),Z4904⟩,⟨⟨Z713,Z7084,Z713,Z713⟩,(R u98 Z1845 98),(R u121 Z3150 121),Z5189⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6006,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,Z7503,Z989,Z989⟩,(R u44 (R Z2245 u36 36) 44),Z3471⟩,⟨⟨(R Z347 u69 69),Z6732,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u10 Z1324 10),Z2444,(R Z4739 u8 8)⟩,⟨⟨(R Z612 u74 74),Z6926,(R Z612 u74 74),(R Z612 u74 74)⟩,Z1547,Z2879,(R Z4981 u36 36)⟩,⟨⟨Z746,Z7127,Z746,Z746⟩,Z1958,(R u55 Z3219 55),Z5436⟩⟩,⟨⟨⟨(R u1 Z101 1),Z6236,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z7634,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,(R u101 Z2316 101),Z3603⟩,⟨⟨Z391,Z6781,Z391,Z391⟩,(R u91 Z1388 91),Z2470,(R Z4772 u8 8)⟩,⟨⟨(R Z668 u69 69),Z6974,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u91 Z1598 91),(R u121 Z2938 121),(R Z5020 u36 36)⟩,⟨⟨Z774,Z7301,Z774,Z774⟩,(R u101 Z1999 101),Z3274,(R Z5670 u36 36)⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z6452,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u118 Z1134 118),Z7700,(R u118 Z1134 118),(R u118 Z1134 118)⟩,Z2367,Z3692⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z6823,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,(R u91 Z1430 91),(R u116 Z2630 116),(R Z4856 u8 8)⟩,⟨⟨(R u10 Z684 10),Z7022,(R u10 Z684 10),(R u10 Z684 10)⟩,Z1658,(R u57 (R u27 Z3003 27) 57),Z5116⟩,⟨⟨Z810,Z7347,Z810,Z810⟩,(R Z2060 u102 102),Z3351,(R Z5761 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5953,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z904,Z7429,Z904,Z904⟩,(R Z2219 u108 108),Z3417⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z6626,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R Z1227 u8 8),Z2431,Z3854⟩,⟨⟨(R u91 Z557 91),Z6889,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1512,(R u55 Z2807 55),Z4913⟩,⟨⟨(R Z720 u74 74),Z7090,(R Z720 u74 74),(R Z720 u74 74)⟩,Z1851,(R u118 Z3186 118),(R Z5237 u36 36)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6046,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 Z1028 116),Z7513,(R u116 Z1028 116),(R u116 Z1028 116)⟩,Z2276,Z3495⟩,⟨⟨(R Z352 u69 69),Z6737,(R Z352 u69 69),(R Z352 u69 69)⟩,(R Z1357 u74 74),(R u44 Z2448 44),(R Z4744 u8 8)⟩,⟨⟨(R Z616 u108 108),Z6937,(R Z616 u108 108),(R Z616 u108 108)⟩,(R u27 Z1554 27),(R u118 Z2899 118),Z4988⟩,⟨⟨Z751,Z7144,Z751,Z751⟩,(R u37 Z1962 37),(R Z3262 u119 119),(R Z5544 u36 36)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6302,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,Z7642,Z1109,Z1109⟩,Z2325,Z3618⟩,⟨⟨Z395,Z6788,Z395,Z395⟩,(R u27 Z1395 27),Z2477,(R Z4806 u8 8)⟩,⟨⟨(R u10 Z672 10),Z6983,(R u10 Z672 10),(R u10 Z672 10)⟩,Z1622,(R u121 Z2942 121),Z5041⟩,⟨⟨Z780,Z7311,Z780,Z780⟩,(R (R (R Z2033 u8 8) u36 36) u38 38),Z3279,Z5729⟩⟩,⟨⟨⟨Z185,Z6470,Z185,Z185⟩,⟨(R u118 Z1139 118),Z7711,(R u118 Z1139 118),(R u118 Z1139 118)⟩,(R Z2376 u102 102),Z3729⟩,⟨⟨(R u10 Z471 10),Z6831,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1470,(R u116 Z2681 116),(R (R Z4864 u8 8) u36 36)⟩,⟨⟨(R u10 Z688 10),Z7056,(R u10 Z688 10),(R u10 Z688 10)⟩,(R (R (R u98 (R Z1761 u97 97) 98) u102 102) u114 114),(R u121 (R u91 Z3041 91) 121),Z5126⟩,⟨⟨Z819,Z7364,Z819,Z819⟩,(R u121 Z2096 121),Z3357,(R Z5771 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5970,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z933 u114 114),Z7443,(R Z933 u114 114),(R Z933 u114 114)⟩,(R u44 Z2224 44),Z3443⟩,⟨⟨(R Z322 u8 8),Z6717,(R Z322 u8 8),(R Z322 u8 8)⟩,Z1251,(R u44 Z2436 44),Z3868⟩,⟨⟨(R u44 (R u10 Z569 10) 44),Z6895,(R u44 (R u10 Z569 10) 44),(R u44 (R u10 Z569 10) 44)⟩,Z1524,(R u55 Z2815 55),Z4930⟩,⟨⟨Z724,Z7110,Z724,Z724⟩,(R u116 Z1863 116),(R u118 Z3198 118),Z5341⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z6078,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R u116 Z1034 116),Z7521,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u37 Z2287 37),Z3550⟩,⟨⟨Z383,Z6743,Z383,Z383⟩,(R u91 Z1379 91),(R u44 Z2452 44),(R Z4751 u8 8)⟩,⟨⟨Z642,Z6947,Z642,Z642⟩,(R u27 Z1570 27),(R u116 Z2903 116),Z5004⟩,⟨⟨Z758,Z7158,Z758,Z758⟩,(R u55 (R u37 Z1972 37) 55),Z3266,Z5599⟩⟩,⟨⟨⟨(R u65 Z129 65),Z6326,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u85 Z1124 85),Z7659,(R u85 Z1124 85),(R u85 Z1124 85)⟩,Z2352,Z3644⟩,⟨⟨Z399,Z6797,Z399,Z399⟩,(R u91 Z1421 91),(R Z2484 u108 108),(R Z4831 u8 8)⟩,⟨⟨(R u10 Z676 10),Z6991,(R u10 Z676 10),(R u10 Z676 10)⟩,Z1635,(R u57 Z2951 57),Z5066⟩,⟨⟨Z787,Z7332,Z787,Z787⟩,(R (R (R Z2037 u8 8) u36 36) u38 38),Z3283,Z5737⟩⟩,⟨⟨⟨Z192,Z6502,Z192,Z192⟩,⟨(R u55 Z1157 55),Z7770,(R u55 Z1157 55),(R u55 Z1157 55)⟩,(R Z2381 u102 102),Z3749⟩,⟨⟨(R u10 Z480 10),Z6848,(R u10 Z480 10),(R u10 Z480 10)⟩,(R u85 Z1493 85),(R u116 (R Z2694 u114 114) 116),(R Z4887 u8 8)⟩,⟨⟨Z699,Z7062,Z699,Z699⟩,(R Z1786 u36 36),(R u116 Z3096 116),Z5140⟩,⟨⟨Z823,Z7387,Z823,Z823⟩,Z2117,Z3375,Z5813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5984,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),Z7463,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u44 Z2230 44),Z3463⟩,⟨⟨Z331,Z6723,Z331,Z331⟩,(R u121 (R u91 Z1293 91) 121),(R u44 Z2440 44),Z3891⟩,⟨⟨(R u44 Z583 44),Z6920,(R u44 Z583 44),(R u44 Z583 44)⟩,Z1536,Z2859,Z4964⟩,⟨⟨Z732,Z7119,Z732,Z732⟩,(R u37 Z1885 37),(R u118 Z3202 118),Z5364⟩⟩,⟨⟨⟨Z88,Z6138,Z88,Z88⟩,⟨(R u85 (R Z1089 u69 69) 85),Z7540,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,(R u101 Z2307 101),Z3579⟩,⟨⟨Z387,Z6768,Z387,Z387⟩,(R u91 Z1383 91),Z2463,(R Z4757 u8 8)⟩,⟨⟨Z654,Z6954,Z654,Z654⟩,(R u91 Z1591 91),(R u121 Z2931 121),(R Z5013 u36 36)⟩,⟨⟨Z770,Z7295,Z770,Z770⟩,(R u101 Z1986 101),Z3270,(R Z5615 u36 36)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6370,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u118 (R u85 Z1128 85) 118),Z7673,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,Z2356,Z3661⟩,⟨⟨Z403,Z6805,Z403,Z403⟩,(R u91 Z1426 91),Z2594,(R Z4842 u8 8)⟩,⟨⟨Z680,Z7008,Z680,Z680⟩,Z1653,(R u121 Z2976 121),Z5084⟩,⟨⟨(R Z801 u8 8),Z7338,(R Z801 u8 8),(R Z801 u8 8)⟩,Z2056,Z3302,Z5750⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z6513,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z1199 u119 119),Z7803,(R Z1199 u119 119),(R Z1199 u119 119)⟩,Z2406,Z3754⟩,⟨⟨(R u10 Z484 10),Z6858,(R u10 Z484 10),(R u10 Z484 10)⟩,Z1502,(R u116 (R Z2699 u114 114) 116),(R Z4900 u8 8)⟩,⟨⟨Z706,Z7074,Z706,Z706⟩,(R Z1813 u97 97),(R u121 Z3137 121),(R Z5155 u36 36)⟩,⟨⟨Z830,Z7403,Z830,Z830⟩,(R (R Z2166 u74 74) u108 108),Z3382,Z5849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5870,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z884,Z7425,Z884,Z884⟩,Z2207,Z3412⟩,⟨⟨(R Z272 u38 38),Z6532,(R Z272 u38 38),(R Z272 u38 38)⟩,Z1219,Z2421,Z3824⟩,⟨⟨(R u91 Z548 91),Z6885,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1507,(R u118 (R (R Z2803 u102 102) u117 117) 118),Z4908⟩,⟨⟨Z717,Z7086,Z717,Z717⟩,(R u116 (R u98 Z1847 98) 116),Z3158,Z5190⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z6008,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1001,Z7504,Z1001,Z1001⟩,(R u44 Z2246 44),Z3472⟩,⟨⟨(R Z348 u69 69),Z6733,(R Z348 u69 69),(R Z348 u69 69)⟩,(R Z1354 u74 74),Z2445,(R Z4740 u8 8)⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z6932,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,Z1549,(R u118 (R u116 Z2896 116) 118),Z4982⟩,⟨⟨Z747,Z7137,Z747,Z747⟩,(R u37 Z1959 37),(R Z3258 u119 119),Z5447⟩⟩,⟨⟨⟨(R u1 Z103 1),Z6246,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1095,Z7635,Z1095,Z1095⟩,(R u101 Z2317 101),Z3613⟩,⟨⟨Z392,Z6784,Z392,Z392⟩,(R u91 Z1389 91),Z2471,(R Z4786 u8 8)⟩,⟨⟨(R Z669 u69 69),Z6976,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1606,(R u121 Z2939 121),Z5029⟩,⟨⟨Z775,Z7302,Z775,Z775⟩,(R Z2009 u119 119),Z3275,Z5691⟩⟩,⟨⟨⟨Z172,Z6458,Z172,Z172⟩,⟨(R u118 Z1136 118),Z7704,(R u118 Z1136 118),(R u118 Z1136 118)⟩,Z2368,Z3694⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z6824,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1446,(R Z2646 u119 119),(R Z4857 u8 8)⟩,⟨⟨Z685,Z7026,Z685,Z685⟩,(R u37 (R u1 Z1672 1) 37),(R u121 (R u91 Z3029 91) 121),(R Z5117 u36 36)⟩,⟨⟨Z816,Z7348,Z816,Z816⟩,(R Z2061 u102 102),Z3352,(R Z5764 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5954,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z908,Z7433,Z908,Z908⟩,(R Z2220 u108 108),Z3418⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z6713,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,Z1239,Z2432,Z3860⟩,⟨⟨Z560,Z6890,Z560,Z560⟩,Z1513,(R u55 Z2808 55),Z4914⟩,⟨⟨Z721,Z7094,Z721,Z721⟩,(R u116 (R u98 Z1856 98) 116),(R u118 Z3192 118),Z5261⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z6054,(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨(R u116 Z1030 116),Z7514,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u37 Z2278 37),Z3545⟩,⟨⟨Z380,Z6739,Z380,Z380⟩,(R Z1358 u74 74),Z2449,(R Z4747 u8 8)⟩,⟨⟨(R (R Z617 u74 74) u108 108),Z6938,(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,(R u27 Z1558 27),(R u118 Z2900 118),Z4990⟩,⟨⟨Z752,Z7146,Z752,Z752⟩,(R u37 Z1969 37),(R Z3263 u119 119),(R Z5588 u36 36)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z6306,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1112,Z7652,Z1112,Z1112⟩,Z2329,Z3619⟩,⟨⟨Z396,Z6792,Z396,Z396⟩,(R u27 Z1399 27),Z2481,(R Z4809 u8 8)⟩,⟨⟨Z673,Z6984,Z673,Z673⟩,Z1626,(R u121 Z2944 121),Z5053⟩,⟨⟨Z781,Z7312,Z781,Z781⟩,(R (R (R Z2034 u8 8) u36 36) u38 38),Z3280,Z5734⟩⟩,⟨⟨⟨Z189,Z6474,Z189,Z189⟩,⟨(R u118 Z1140 118),Z7718,(R u118 Z1140 118),(R u118 Z1140 118)⟩,(R Z2377 u102 102),Z3743⟩,⟨⟨(R u10 Z472 10),Z6833,(R u10 Z472 10),(R u10 Z472 10)⟩,(R u85 Z1475 85),(R u116 Z2683 116),(R Z4876 u8 8)⟩,⟨⟨(R u10 Z689 10),Z7057,(R u10 Z689 10),(R u10 Z689 10)⟩,(R (R u98 (R Z1762 u97 97) 98) u114 114),Z3052,(R Z5128 u36 36)⟩,⟨⟨Z820,Z7371,Z820,Z820⟩,(R u121 Z2100 121),Z3359,(R Z5773 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5972,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z934 u114 114),Z7453,(R Z934 u114 114),(R Z934 u114 114)⟩,(R u44 Z2226 44),Z3445⟩,⟨⟨(R Z323 u8 8),Z6719,(R Z323 u8 8),(R Z323 u8 8)⟩,Z1253,Z2437,Z3875⟩,⟨⟨(R u10 Z576 10),Z6896,(R u10 Z576 10),(R u10 Z576 10)⟩,Z1525,(R u55 Z2817 55),Z4954⟩,⟨⟨Z726,Z7112,Z726,Z726⟩,(R u37 Z1879 37),(R u118 Z3199 118),Z5348⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6080,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1036,Z7531,Z1036,Z1036⟩,(R u37 Z2290 37),Z3572⟩,⟨⟨Z384,Z6747,Z384,Z384⟩,(R u91 Z1380 91),(R u44 Z2453 44),(R Z4753 u8 8)⟩,⟨⟨Z643,Z6950,Z643,Z643⟩,(R u91 Z1584 91),(R u116 Z2904 116),Z5005⟩,⟨⟨Z759,Z7162,Z759,Z759⟩,(R u37 Z1973 37),Z3267,Z5601⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6354,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z7661,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,(R Z2353 u38 38),Z3645⟩,⟨⟨Z400,Z6798,Z400,Z400⟩,(R u91 Z1422 91),(R Z2486 u108 108),(R Z4835 u8 8)⟩,⟨⟨(R u10 Z677 10),Z7001,(R u10 Z677 10),(R u10 Z677 10)⟩,Z1644,(R u57 Z2953 57),Z5074⟩,⟨⟨Z789,Z7334,Z789,Z789⟩,Z2047,Z3284,Z5747⟩⟩,⟨⟨⟨Z193,Z6503,Z193,Z193⟩,⟨(R u55 Z1158 55),Z7771,(R u55 Z1158 55),(R u55 Z1158 55)⟩,Z2382,Z3750⟩,⟨⟨(R u10 Z481 10),Z6850,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1496,(R u116 (R Z2695 u114 114) 116),(R Z4888 u8 8)⟩,⟨⟨Z700,Z7063,Z700,Z700⟩,(R Z1787 u36 36),(R Z3101 u108 108),Z5141⟩,⟨⟨Z825,Z7399,Z825,Z825⟩,(R u44 (R u10 Z2130 10) 44),Z3376,Z5822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5994,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z967 91),Z7467,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u44 Z2233 44),Z3465⟩,⟨⟨Z332,Z6725,Z332,Z332⟩,(R u121 (R u91 Z1295 91) 121),(R u44 Z2441 44),(R Z4733 u8 8)⟩,⟨⟨(R u44 Z585 44),Z6921,(R u44 Z585 44),(R u44 Z585 44)⟩,Z1539,(R u55 Z2867 55),Z4965⟩,⟨⟨Z733,Z7120,Z733,Z733⟩,(R (R u37 Z1888 37) u38 38),(R u118 Z3204 118),Z5365⟩⟩,⟨⟨⟨(R u1 Z89 1),Z6233,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z7541,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,(R u101 Z2310 101),Z3589⟩,⟨⟨Z388,Z6771,Z388,Z388⟩,(R u91 Z1384 91),Z2464,(R (R Z4758 u8 8) u36 36)⟩,⟨⟨Z660,Z6958,Z660,Z660⟩,(R u91 Z1592 91),(R u121 Z2932 121),(R Z5014 u36 36)⟩,⟨⟨Z771,Z7296,Z771,Z771⟩,(R u101 Z1988 101),Z3271,Z5636⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z6449,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1129 85),Z7677,(R u85 Z1129 85),(R u85 Z1129 85)⟩,Z2358,Z3689⟩,⟨⟨Z404,Z6818,Z404,Z404⟩,(R u91 Z1427 91),(R u55 Z2606 55),(R (R Z4849 u8 8) u36 36)⟩,⟨⟨Z681,Z7010,Z681,Z681⟩,Z1654,(R u121 Z2978 121),Z5101⟩,⟨⟨(R Z803 u8 8),Z7342,(R Z803 u8 8),(R Z803 u8 8)⟩,Z2057,Z3303,Z5751⟩⟩,⟨⟨⟨Z247,Z6514,Z247,Z247⟩,⟨Z1201,Z7807,Z1201,Z1201⟩,Z2409,Z3756⟩,⟨⟨(R u10 Z485 10),Z6862,(R u10 Z485 10),(R u10 Z485 10)⟩,Z1503,(R u118 Z2794 118),(R Z4901 u8 8)⟩,⟨⟨Z707,Z7076,Z707,Z707⟩,(R Z1814 u97 97),(R u121 Z3138 121),Z5175⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z7405,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,Z2170,Z3384,Z5850⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5871,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z894,Z7426,Z894,Z894⟩,Z2214,Z3413⟩,⟨⟨Z287,Z6572,Z287,Z287⟩,(R Z1224 u8 8),Z2429,Z3835⟩,⟨⟨(R u91 Z550 91),Z6886,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1510,(R u118 (R (R (R Z2804 u102 102) u114 114) u117 117) 118),Z4910⟩,⟨⟨(R Z718 u74 74),Z7087,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u98 Z1848 98),Z3174,Z5191⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6030,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 Z1019 116),Z7506,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R u44 (R Z2248 u36 36) 44),Z3475⟩,⟨⟨(R Z349 u69 69),Z6734,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1355,(R u44 Z2446 44),(R (R Z4741 u8 8) u36 36)⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z6934,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,Z1551,(R u118 (R u116 Z2897 116) 118),Z4983⟩,⟨⟨Z749,Z7139,Z749,Z749⟩,(R u37 Z1960 37),(R Z3259 u119 119),Z5457⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6276,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1106,Z7637,Z1106,Z1106⟩,(R u101 Z2320 101),Z3614⟩,⟨⟨Z393,Z6785,Z393,Z393⟩,(R u91 Z1392 91),Z2475,(R Z4802 u8 8)⟩,⟨⟨(R Z670 u69 69),Z6977,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1620,(R u121 Z2940 121),(R Z5036 u114 114)⟩,⟨⟨Z777,Z7306,Z777,Z777⟩,Z2011,Z3276,(R Z5713 u36 36)⟩⟩,⟨⟨⟨Z174,Z6462,Z174,Z174⟩,⟨(R u118 Z1137 118),Z7706,(R u118 Z1137 118),(R u118 Z1137 118)⟩,Z2371,Z3696⟩,⟨⟨(R u65 Z443 65),Z6828,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1447,(R u116 Z2678 116),(R Z4858 u8 8)⟩,⟨⟨Z686,Z7030,Z686,Z686⟩,(R (R (R u98 (R Z1759 u97 97) 98) u102 102) u114 114),(R u121 (R u91 Z3038 91) 121),Z5119⟩,⟨⟨Z817,Z7352,Z817,Z817⟩,(R Z2063 u102 102),Z3353,(R Z5765 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5955,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z931 u114 114),Z7436,(R Z931 u114 114),(R Z931 u114 114)⟩,(R Z2221 u108 108),Z3420⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z6715,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1248,Z2433,Z3861⟩,⟨⟨Z565,Z6892,Z565,Z565⟩,Z1519,(R u55 Z2810 55),Z4920⟩,⟨⟨(R Z722 u74 74),Z7107,(R Z722 u74 74),(R Z722 u74 74)⟩,(R u98 Z1857 98),(R u118 Z3193 118),Z5307⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6056,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1031 116),Z7516,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u37 Z2284 37),Z3546⟩,⟨⟨Z381,Z6740,Z381,Z381⟩,(R u27 Z1377 27),Z2450,(R Z4748 u8 8)⟩,⟨⟨Z618,Z6940,Z618,Z618⟩,(R u27 Z1559 27),(R u118 Z2901 118),Z4991⟩,⟨⟨Z754,Z7147,Z754,Z754⟩,(R u55 (R u37 Z1970 37) 55),Z3264,Z5591⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6317,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 Z1122 85),Z7654,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2350 u38 38),Z3620⟩,⟨⟨Z397,Z6794,Z397,Z397⟩,(R u27 Z1401 27),(R Z2482 u108 108),(R Z4826 u8 8)⟩,⟨⟨Z674,Z6986,Z674,Z674⟩,Z1628,(R u121 Z2945 121),Z5062⟩,⟨⟨Z783,Z7314,Z783,Z783⟩,(R (R Z2035 u8 8) u38 38),Z3281,Z5735⟩⟩,⟨⟨⟨Z190,Z6490,Z190,Z190⟩,⟨(R u118 Z1141 118),Z7722,(R u118 Z1141 118),(R u118 Z1141 118)⟩,(R Z2379 u102 102),Z3745⟩,⟨⟨(R u10 Z475 10),Z6834,(R u10 Z475 10),(R u10 Z475 10)⟩,(R u85 Z1481 85),(R u116 Z2692 116),(R Z4882 u8 8)⟩,⟨⟨(R u10 Z690 10),Z7059,(R u10 Z690 10),(R u10 Z690 10)⟩,(R (R (R u98 (R Z1763 u97 97) 98) u102 102) u114 114),(R u44 Z3071 44),Z5131⟩,⟨⟨Z821,Z7372,Z821,Z821⟩,(R u121 Z2102 121),Z3372,(R Z5783 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5974,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z935 u114 114),Z7455,(R Z935 u114 114),(R Z935 u114 114)⟩,(R u44 Z2227 44),Z3446⟩,⟨⟨(R Z324 u8 8),Z6720,(R Z324 u8 8),(R Z324 u8 8)⟩,(R u57 (R u27 Z1267 27) 57),Z2438,Z3879⟩,⟨⟨(R u44 (R u10 Z578 10) 44),Z6900,(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,Z1533,(R u55 Z2821 55),Z4955⟩,⟨⟨Z728,Z7113,Z728,Z728⟩,(R u37 Z1880 37),Z3200,Z5350⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6122,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u85 Z1069 85),Z7533,(R u85 Z1069 85),(R u85 Z1069 85)⟩,(R u37 Z2291 37),Z3574⟩,⟨⟨Z385,Z6764,Z385,Z385⟩,(R u91 Z1381 91),(R u44 Z2454 44),(R Z4755 u8 8)⟩,⟨⟨Z648,Z6951,Z648,Z648⟩,(R u91 Z1586 91),Z2905,Z5010⟩,⟨⟨Z765,Z7166,Z765,Z765⟩,(R u55 (R u37 Z1974 37) 55),Z3268,Z5604⟩⟩,⟨⟨⟨Z139,Z6358,Z139,Z139⟩,⟨(R u85 Z1126 85),Z7662,(R u85 Z1126 85),(R u85 Z1126 85)⟩,(R Z2354 u38 38),Z3647⟩,⟨⟨Z401,Z6800,Z401,Z401⟩,(R u91 Z1423 91),(R Z2487 u108 108),(R Z4837 u8 8)⟩,⟨⟨(R u10 Z678 10),Z7003,(R u10 Z678 10),(R u10 Z678 10)⟩,Z1646,(R u121 Z2973 121),Z5075⟩,⟨⟨Z796,Z7335,Z796,Z796⟩,Z2054,Z3288,Z5748⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z6504,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1177 85),Z7775,(R u85 Z1177 85),(R u85 Z1177 85)⟩,Z2403,Z3752⟩,⟨⟨(R u10 Z482 10),Z6851,(R u10 Z482 10),(R u10 Z482 10)⟩,Z1500,(R u116 (R Z2696 u114 114) 116),(R Z4898 u8 8)⟩,⟨⟨Z701,Z7068,Z701,Z701⟩,(R Z1788 u36 36),(R u57 Z3112 57),Z5144⟩,⟨⟨Z826,Z7400,Z826,Z826⟩,(R u98 Z2148 98),Z3378,Z5834⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z5998,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z971 91),Z7474,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u44 Z2239 44),Z3469⟩,⟨⟨Z334,Z6726,Z334,Z334⟩,(R u121 (R u91 Z1296 91) 121),(R u44 Z2442 44),(R Z4736 u8 8)⟩,⟨⟨Z596,Z6923,Z596,Z596⟩,Z1545,(R u55 Z2868 55),(R Z4969 u36 36)⟩,⟨⟨Z734,Z7122,Z734,Z734⟩,(R u101 Z1895 101),Z3207,Z5370⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6234,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z7545,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,(R u101 Z2311 101),Z3595⟩,⟨⟨Z389,Z6773,Z389,Z389⟩,(R u91 Z1385 91),Z2465,(R Z4761 u8 8)⟩,⟨⟨(R Z665 u69 69),Z6971,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1596 91),(R u121 Z2933 121),(R Z5017 u36 36)⟩,⟨⟨Z772,Z7298,Z772,Z772⟩,(R u101 Z1995 101),Z3272,Z5637⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z6450,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u118 (R u85 Z1130 85) 118),Z7681,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,Z2361,Z3690⟩,⟨⟨Z405,Z6820,Z405,Z405⟩,(R u91 Z1428 91),(R u55 Z2613 55),(R Z4852 u8 8)⟩,⟨⟨(R u10 Z682 10),Z7011,(R u10 Z682 10),(R u10 Z682 10)⟩,Z1656,(R u121 Z2979 121),Z5104⟩,⟨⟨Z805,Z7344,Z805,Z805⟩,(R Z2058 u102 102),Z3319,Z5752⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u38 38),Z6515,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1206,Z7811,Z1206,Z1206⟩,Z2413,Z3757⟩,⟨⟨(R u91 Z541 91),Z6869,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1504,(R u118 (R (R (R Z2800 u102 102) u114 114) u117 117) 118),(R Z4902 u8 8)⟩,⟨⟨Z711,Z7077,Z711,Z711⟩,(R Z1815 u97 97),(R u121 Z3143 121),Z5176⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z7406,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,(R u44 Z2172 44),Z3385,Z5851⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5872,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z901,Z7428,Z901,Z901⟩,(R Z2217 u108 108),Z3415⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z6612,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R Z1225 u8 8),Z2430,Z3841⟩,⟨⟨(R u91 Z554 91),Z6887,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1511,(R u118 (R (R Z2805 u102 102) u114 114) 118),(R Z4911 u36 36)⟩,⟨⟨(R Z719 u74 74),Z7089,(R Z719 u74 74),(R Z719 u74 74)⟩,(R u116 Z1850 116),Z3181,Z5192⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z6042,(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u116 Z1022 116),Z7507,(R u116 Z1022 116),(R u116 Z1022 116)⟩,(R u44 (R Z2249 u36 36) 44),Z3489⟩,⟨⟨(R Z350 u69 69),Z6736,(R Z350 u69 69),(R Z350 u69 69)⟩,(R Z1356 u74 74),(R u44 Z2447 44),(R Z4742 u8 8)⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z6935,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,Z1552,(R u118 (R u116 Z2898 116) 118),Z4984⟩,⟨⟨Z750,Z7140,Z750,Z750⟩,(R u55 (R u37 Z1961 37) 55),Z3260,Z5493⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6296,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1107,Z7638,Z1107,Z1107⟩,(R u101 Z2322 101),Z3616⟩,⟨⟨Z394,Z6787,Z394,Z394⟩,(R u91 Z1393 91),Z2476,(R (R Z4803 u8 8) u36 36)⟩,⟨⟨Z671,Z6981,Z671,Z671⟩,Z1621,(R u121 Z2941 121),Z5038⟩,⟨⟨Z778,Z7309,Z778,Z778⟩,(R (R Z2032 u36 36) u38 38),Z3277,Z5717⟩⟩,⟨⟨⟨Z180,Z6464,Z180,Z180⟩,⟨Z1138,Z7707,Z1138,Z1138⟩,Z2374,Z3727⟩,⟨⟨(R u10 Z460 10),Z6830,(R u10 Z460 10),(R u10 Z460 10)⟩,(R Z1469 u21 21),(R u116 Z2679 116),(R (R Z4861 u8 8) u36 36)⟩,⟨⟨Z687,Z7053,Z687,Z687⟩,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R u121 (R u91 Z3040 91) 121),Z5120⟩,⟨⟨Z818,Z7362,Z818,Z818⟩,(R u121 Z2093 121),Z3355,(R Z5770 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5958,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z932 u114 114),Z7439,(R Z932 u114 114),(R Z932 u114 114)⟩,Z2222,Z3441⟩,⟨⟨Z300,Z6716,Z300,Z300⟩,Z1249,Z2435,Z3866⟩,⟨⟨(R u10 Z567 10),Z6893,(R u10 Z567 10),(R u10 Z567 10)⟩,Z1521,(R u55 Z2813 55),Z4924⟩,⟨⟨(R Z723 u74 74),Z7109,(R Z723 u74 74),(R Z723 u74 74)⟩,(R u116 (R u98 Z1860 98) 116),(R u118 Z3195 118),Z5340⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6058,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1033 116),Z7517,(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u37 Z2285 37),Z3548⟩,⟨⟨Z382,Z6742,Z382,Z382⟩,(R u91 Z1378 91),Z2451,(R Z4750 u8 8)⟩,⟨⟨Z640,Z6941,Z640,Z640⟩,(R u27 Z1565 27),(R u116 Z2902 116),Z5003⟩,⟨⟨Z755,Z7151,Z755,Z755⟩,(R u37 Z1971 37),Z3265,(R Z5598 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6319,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u85 Z1123 85),Z7655,(R u85 Z1123 85),(R u85 Z1123 85)⟩,(R Z2351 u38 38),Z3642⟩,⟨⟨Z398,Z6795,Z398,Z398⟩,(R u27 Z1402 27),(R Z2483 u108 108),(R Z4827 u8 8)⟩,⟨⟨Z675,Z6987,Z675,Z675⟩,Z1631,(R u57 Z2950 57),(R Z5063 u36 36)⟩,⟨⟨Z784,Z7319,Z784,Z784⟩,(R (R Z2036 u8 8) u36 36),Z3282,Z5736⟩⟩,⟨⟨⟨Z191,Z6501,Z191,Z191⟩,⟨Z1148,Z7726,Z1148,Z1148⟩,(R Z2380 u102 102),Z3746⟩,⟨⟨(R u10 Z478 10),Z6838,(R u10 Z478 10),(R u10 Z478 10)⟩,(R u85 Z1487 85),(R u116 Z2693 116),(R (R Z4883 u8 8) u114 114)⟩,⟨⟨Z691,Z7060,Z691,Z691⟩,Z1765,(R Z3074 u52 52),Z5139⟩,⟨⟨Z822,Z7383,Z822,Z822⟩,(R u121 Z2106 121),Z3373,(R Z5785 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5982,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z7462,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u44 Z2229 44),Z3449⟩,⟨⟨Z326,Z6722,Z326,Z326⟩,(R u121 (R u91 Z1284 91) 121),Z2439,Z3881⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z6917,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,Z1534,(R u55 Z2830 55),Z4959⟩,⟨⟨Z729,Z7117,Z729,Z729⟩,(R u37 Z1881 37),(R u118 Z3201 118),Z5352⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z6134,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u85 Z1070 85),Z7534,(R u85 Z1070 85),(R u85 Z1070 85)⟩,(R u101 Z2304 101),Z3575⟩,⟨⟨Z386,Z6767,Z386,Z386⟩,(R u91 Z1382 91),Z2455,(R Z4756 u8 8)⟩,⟨⟨Z650,Z6953,Z650,Z650⟩,(R u91 Z1590 91),(R u57 Z2929 57),(R Z5012 u36 36)⟩,⟨⟨Z768,Z7293,Z768,Z768⟩,(R u101 Z1985 101),Z3269,Z5607⟩⟩,⟨⟨⟨Z141,Z6366,Z141,Z141⟩,⟨(R u85 Z1127 85),Z7666,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2355 u38 38),Z3651⟩,⟨⟨Z402,Z6801,Z402,Z402⟩,(R u91 Z1424 91),(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z4838 u8 8)⟩,⟨⟨Z679,Z7004,Z679,Z679⟩,Z1652,(R u121 Z2975 121),Z5077⟩,⟨⟨(R Z799 u8 8),Z7337,(R Z799 u8 8),(R Z799 u8 8)⟩,Z2055,Z3289,Z5749⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6510,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1188 85),Z7790,(R u85 Z1188 85),(R u85 Z1188 85)⟩,Z2404,Z3753⟩,⟨⟨(R u10 Z483 10),Z6857,(R u10 Z483 10),(R u10 Z483 10)⟩,Z1501,(R u116 (R Z2697 u114 114) 116),(R Z4899 u8 8)⟩,⟨⟨Z705,Z7073,Z705,Z705⟩,(R Z1812 u97 97),(R u121 Z3132 121),Z5145⟩,⟨⟨Z827,Z7402,Z827,Z827⟩,(R u98 Z2160 98),Z3380,Z5847⟩⟩⟩,⟨⟨⟨⟨Z35,Z6000,Z35,Z35⟩,⟨(R u91 Z980 91),Z7482,(R u91 Z980 91),(R u91 Z980 91)⟩,(R u44 Z2242 44),Z3470⟩,⟨⟨Z336,Z6730,Z336,Z336⟩,Z1307,Z2443,(R Z4738 u8 8)⟩,⟨⟨Z608,Z6924,Z608,Z608⟩,Z1546,(R u55 Z2869 55),Z4980⟩,⟨⟨Z739,Z7123,Z739,Z739⟩,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u117 117),Z3211,Z5371⟩⟩,⟨⟨⟨(R u1 Z99 1),Z6235,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z7560,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,(R u101 Z2313 101),Z3602⟩,⟨⟨Z390,Z6779,Z390,Z390⟩,(R u91 Z1387 91),Z2469,(R Z4771 u8 8)⟩,⟨⟨(R Z666 u69 69),Z6973,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1597 91),(R u121 Z2934 121),(R Z5018 u36 36)⟩,⟨⟨Z773,Z7299,Z773,Z773⟩,(R u101 Z1997 101),Z3273,Z5656⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6451,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u118 (R u85 Z1131 85) 118),Z7697,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,Z2362,Z3691⟩,⟨⟨Z406,Z6821,Z406,Z406⟩,(R u91 Z1429 91),(R u116 Z2623 116),(R Z4855 u8 8)⟩,⟨⟨(R u10 Z683 10),Z7015,(R u10 Z683 10),(R u10 Z683 10)⟩,Z1657,(R u121 Z2982 121),Z5111⟩,⟨⟨Z807,Z7345,Z807,Z807⟩,(R Z2059 u102 102),Z3321,(R Z5757 u36 36)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z6516,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1208,Z7836,Z1208,Z1208⟩,Z2415,Z3763⟩,⟨⟨(R u91 Z544 91),Z6873,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1505,(R u118 (R (R Z2801 u114 114) u117 117) 118),(R Z4903 u8 8)⟩,⟨⟨Z712,Z7083,Z712,Z712⟩,(R Z1817 u97 97),(R u121 Z3144 121),Z5177⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z7410,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,(R u44 Z2175 44),Z3386,Z5852⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19088 ok19088)
