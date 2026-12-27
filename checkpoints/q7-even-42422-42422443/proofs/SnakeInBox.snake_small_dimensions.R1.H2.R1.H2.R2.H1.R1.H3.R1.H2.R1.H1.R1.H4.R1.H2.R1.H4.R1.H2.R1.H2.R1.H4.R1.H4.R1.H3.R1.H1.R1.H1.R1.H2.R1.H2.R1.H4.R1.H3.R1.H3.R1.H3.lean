import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s39109 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490073) (lf 57349) (lf 57349)) (node (lf 10537361557) (lf 1035935129162006586) (lf 10537361557) (lf 10537361557)) (node (lf 4362543129) (lf 9372080988917983051816) (lf 4362543129) (lf 4362543129)) (node (lf 138553096568988) (lf 7674638242969750470664) (lf 138553096568988) (lf 138553096568988))) (node (node (lf 22541666164743) (lf 3195211) (lf 22541666164743) (lf 22541666164743)) (node (lf 864779649745617040) (lf 810733704497758236) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1564735) (lf 107764153122824) (lf 1564735) (lf 1564735)) (node (lf 16175112393) (lf 5682263785514463297550) (lf 16175112393) (lf 16175112393))) (node (node (lf 97316511015049) (lf 92368640958504) (lf 97316511015049) (lf 97316511015049)) (node (lf 11342766217) (lf 117657408634966) (lf 11342766217) (lf 11342766217)) (node (lf 127008023060679) (lf 1062947928283119636) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056439) (lf 8707709960891962720276) (lf 2056439) (lf 2056439))) (node (node (lf 10671546515) (lf 107212987695134) (lf 10671546515) (lf 10671546515)) (node (lf 97318524493969) (lf 9298023790048298139676) (lf 97318524493969) (lf 97318524493969)) (node (lf 184725470445649) (lf 114362363281459) (lf 184725470445649) (lf 184725470445649)) (node (lf 16980599021) (lf 7305757426680649449520) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1138823) (lf 3309861) (lf 1138823) (lf 1138823)) (node (lf 18144022454287) (lf 109964249989192) (lf 18144022454287) (lf 18144022454287)) (node (lf 4228341787) (lf 1080969475228827712) (lf 4228341787) (lf 4228341787)) (node (lf 1576329145255378974) (lf 6493893502061884063756) (lf 1576329145255378974) (lf 1576329145255378974))) (node (node (lf 110510650499205) (lf 3514795) (lf 110510650499205) (lf 110510650499205)) (node (lf 10773348927599102173218) (lf 783718703803252776) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12819226783) (lf 1112473779751305228) (lf 12819226783) (lf 12819226783)) (node (lf 200118633341028) (lf 6493974567954688507918) (lf 200118633341028) (lf 200118633341028))) (node (node (lf 7674566190327676371080) (lf 13087408224) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 103915728511141) (lf 810742501127651352) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646791) (lf 936833392875012122) (lf 1646791) (lf 1646791)) (node (lf 8389566517) (lf 882802294323019802) (lf 8389566517) (lf 8389566517))) (node (node (lf 101715631349909) (lf 107213658980392) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855301943827363070096) (lf 900814494077878302) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 14698602707) (lf 6051162634893771505672) (lf 14698602707) (lf 14698602707)) (node (lf 140204511772862) (lf 1062958376864809030) (lf 140204511772862) (lf 140204511772862)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 855771900802187406) (lf 1080989264223535204) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 68723570860061) (lf 8855274920576303972398) (lf 68723570860061) (lf 68723570860061)) (node (lf 1603345245797105700) (lf 6493947545257412608012) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 17985282052) (lf 3309935) (lf 17985282052) (lf 17985282052)) (node (lf 8412490009117514285188) (lf 125355869470820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575601) (lf 1112518859728715788) (lf 12953575601) (lf 12953575601)) (node (lf 8523751471) (lf 882808890587578382) (lf 8523751471) (lf 8523751471))) (node (node (lf 1220629) (lf 1080971123154092056) (lf 1220629) (lf 1220629)) (node (lf 1433647) (lf 8855148809891132719132) (lf 1433647) (lf 1433647)) (node (lf 1794253) (lf 806241101328810020) (lf 1794253) (lf 1794253)) (node (lf 2023655) (lf 7305649331493499338784) (lf 2023655) (lf 2023655))) (node (node (lf 50031738740763) (lf 131952939196528) (lf 50031738740763) (lf 50031738740763)) (node (lf 103916265447589) (lf 810742502201393192) (lf 103916265447589) (lf 103916265447589)) (node (lf 16443416725) (lf 8707502788712033533960) (lf 16443416725) (lf 16443416725)) (lf 3326211))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1543626759) (lf 1543626759)) (node (lf 10625756967207516225564) (lf 139651063988344) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115557138605) (lf 1080981565830070358) (lf 106115557138605) (lf 106115557138605)) (node (lf 130307497435301) (lf 8707601870102859120652) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1215997190170861574) (lf 3187075) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 8486285992611741450374) (lf 1080962876280012852) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1614019) (lf 1062947927880466446) (lf 1614019) (lf 1614019)) (node (lf 16175177905) (lf 882793497827213332) (lf 16175177905) (lf 16175177905))) (node (node (lf 117108525703317) (lf 954870333855924252) (lf 117108525703317) (lf 117108525703317)) (node (lf 104465350049934) (lf 94568469757980) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027432077) (lf 936847140595564592) (lf 14027432077) (lf 14027432077)) (node (lf 17114816731) (lf 8707755003485306273824) (lf 17114816731) (lf 17114816731))) (node (node (lf 18143888236565) (lf 1144021519413788718) (lf 18143888236565) (lf 18143888236565)) (node (lf 2023609) (lf 810740299956912168) (lf 2023609) (lf 2023609)) (node (lf 117661972889752) (lf 8707556831907562078216) (lf 117661972889752) (lf 117661972889752)) (lf 3326221)))) (node (node (node (node (lf 155655) (lf 3277083) (lf 155655) (lf 155655)) (node (lf 88521223348365) (lf 963877535526600768) (lf 88521223348365) (lf 88521223348365)) (node (lf 8120639513) (lf 1080959579624177710) (lf 8120639513) (lf 8120639513)) (node (lf 6510305367) (lf 7674692286165279014920) (lf 6510305367) (lf 6510305367))) (node (node (lf 9740061028098481635332) (lf 3178833) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 303139) (lf 963856091828633628) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 891811141637423112) (lf 8523358271) (lf 8523358271)) (node (lf 131956832239816) (lf 882786900354695182) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 114910844559503) (lf 95667176431662) (lf 114910844559503) (lf 114910844559503)) (node (lf 12416524453) (lf 9664659552) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 806234503587856410) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056371) (lf 7674737328758622568468) (lf 2056371) (lf 2056371))) (node (node (lf 14429642887) (lf 1144021518340046878) (lf 14429642887) (lf 14429642887)) (node (lf 106114751766697) (lf 963856090218020892) (lf 106114751766697) (lf 106114751766697)) (node (lf 1080978823360118984) (lf 129755526299699) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 2072821) (lf 936856486444400688) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1204363) (lf 3457321) (lf 1204363) (lf 1204363)) (node (lf 2080595991) (lf 117660831187030) (lf 2080595991) (lf 2080595991)) (node (lf 138001394393243) (lf 117659287683158) (lf 138001394393243) (lf 138001394393243)) (node (lf 6913040483) (lf 7674485122781442850828) (lf 6913040483) (lf 6913040483))) (node (node (lf 110512261177481) (lf 3457381) (lf 110512261177481) (lf 110512261177481)) (node (lf 95119098552483) (lf 900812294115098664) (lf 95119098552483) (lf 95119098552483)) (node (lf 35738356260897) (lf 806241099718197260) (lf 35738356260897) (lf 35738356260897)) (node (lf 139104396091627) (lf 7674566188674247294990) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7674638256168252833928) (lf 131951060148336) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130304812916909) (lf 1135001674298916888) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399365) (lf 806234503990509600) (lf 14027399365) (lf 14027399365)) (node (lf 16980549861) (lf 882808891392884762) (lf 16980549861) (lf 16980549861))) (node (node (lf 101715631349897) (lf 95669055479854) (lf 101715631349897) (lf 101715631349897)) (node (lf 417827) (lf 94568604172318) (lf 417827) (lf 417827)) (node (lf 186922681647124) (lf 7305541231908302716936) (lf 186922681647124) (lf 186922681647124)) (lf 16980517057))) (node (node (node (lf 10000375941) (lf 3473717) (lf 10000375941) (lf 10000375941)) (node (lf 35736342749213) (lf 1135032459752079460) (lf 35736342749213) (lf 35736342749213)) (node (lf 68723570810909) (lf 837768493180338228) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789605) (lf 8707556834106585333772) (lf 15369789605) (lf 15369789605))) (node (node (lf 95117487743109) (lf 3359091) (lf 95117487743109) (lf 95117487743109)) (node (lf 1368103) (lf 810743600102408238) (lf 1368103) (lf 1368103)) (node (lf 106115557105825) (lf 806232303759261710) (lf 106115557105825) (lf 106115557105825)) (node (lf 201219084517422) (lf 891820487888912398) (lf 201219084517422) (lf 201219084517422))) (node (node (lf 83417800140907063963435012) (lf 756690508633669660) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3288719399) (lf 6641584557038233780252) (lf 3288719399) (lf 3288719399)) (node (lf 1794255) (lf 107763146350628) (lf 1794255) (lf 1794255)) (node (lf 206716307161144) (lf 882802294725672992) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 10404369013426501156891) (lf 138551552737404) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103915996881045) (lf 1080958479844114472) (lf 103915996881045) (lf 103915996881045)) (node (lf 5839052823) (lf 6936642379230459625480) (lf 5839052823) (lf 5839052823)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 88521357631633) (lf 94568201715736) (lf 88521357631633) (lf 88521357631633)) (node (lf 139101174472877) (lf 806221308240166920) (lf 139101174472877) (lf 139101174472877)) (node (lf 6913024071) (lf 7674638245168773726220) (lf 6913024071) (lf 6913024071))) (node (node (lf 113810124972175) (lf 3416479) (lf 113810124972175) (lf 113810124972175)) (node (lf 26940786663433) (lf 1080966174814896186) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377182341) (lf 806232304161914900) (lf 125908377182341) (lf 125908377182341)) (node (lf 16174948529) (lf 6493992585651732906004) (lf 16174948529) (lf 16174948529))) (node (node (lf 117110136348821) (lf 1026927927893983260) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 6641611578635998052380) (lf 62126769446959) (lf 62126769446959)) (node (lf 1941709) (lf 107764757454908) (lf 1941709) (lf 1941709)) (node (lf 9372081034554964132026) (lf 7674638258362913259556) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 33537051025429) (lf 107214464090164) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564839) (lf 837761897721184296) (lf 1564839) (lf 1564839)) (node (lf 745555) (lf 882793497021906952) (lf 745555) (lf 745555)) (lf 3260687)))) (node (node (node (node (lf 548883) (lf 3211553) (lf 548883) (lf 548883)) (node (lf 10805813389) (lf 1080971125838446656) (lf 10805813389) (lf 10805813389)) (node (lf 12953526441) (lf 98967590010932) (lf 12953526441) (lf 12953526441)) (node (lf 6510272543) (lf 1062957273326649352) (lf 6510272543) (lf 6510272543))) (node (node (lf 9740205152083657170948) (lf 3293521) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15235063971) (lf 1144000076923781148) (lf 15235063971) (lf 15235063971)) (node (lf 8523341855) (lf 1112503466297262088) (lf 8523341855) (lf 8523341855)) (node (lf 131956832010408) (lf 6051225688587089690638) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 97317584773261) (lf 107214464483380) (lf 97317584773261) (lf 97317584773261)) (node (lf 11879653513) (lf 1135039057157390448) (lf 11879653513) (lf 11879653513)) (node (lf 180324806475784) (lf 846775146571595802) (lf 180324806475784) (lf 180324806475784)) (node (lf 9224480056518695862450) (lf 6493974574551758274586) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 18143619768329) (lf 878307491728326696) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 1144000075715575836) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080978823360086160) (lf 936857586157355078) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2072765) (lf 8707800048277673082928) (lf 2072765) (lf 2072765)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 105014166282395) (lf 1144031966183538774) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126003273486450842) (lf 11543707744) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15772475619) (lf 6493920523659648335884) (lf 15772475619) (lf 15772475619))) (node (node (lf 7379454317793297612932) (lf 3178861) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 99517413531813) (lf 92368641392680) (lf 99517413531813) (lf 99517413531813)) (node (lf 35737953509409) (lf 107764153155596) (lf 35737953509409) (lf 35737953509409)) (node (lf 9298240007368016167116) (lf 882795696447848462) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5570207763) (lf 138551552508028) (lf 5570207763) (lf 5570207763)) (node (lf 130303739076749) (lf 1080947480969609240) (lf 130303739076749) (lf 130303739076749)) (node (lf 13490495625) (lf 107764153319456) (lf 13490495625) (lf 13490495625)) (node (lf 16443547829) (lf 936856484968005658) (lf 16443547829) (lf 16443547829))) (node (node (lf 6789122479188201341064) (lf 102266124656698) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466531) (lf 8855220868584682405918) (lf 1466531) (lf 1466531)) (node (lf 14295916741) (lf 5682236760618164142088) (lf 14295916741) (lf 14295916741)) (lf 139654890127552))) (node (node (node (lf 13221666949) (lf 3473719) (lf 13221666949) (lf 13221666949)) (node (lf 53330676293663) (lf 1080990367493259366) (lf 53330676293663) (lf 53330676293663)) (node (lf 11658900736126696718364) (lf 864793389479493690) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 16443613413) (lf 882793497290342412) (lf 16443613413) (lf 16443613413))) (node (node (lf 7526974222789667537028) (lf 3252619) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11342766243) (lf 95667176079406) (lf 11342766243) (lf 11342766243)) (node (lf 12953526449) (lf 806241099852414990) (lf 12953526449) (lf 12953526449)) (node (lf 7584194609) (lf 8707800029585975410702) (lf 7584194609) (lf 7584194609))) (node (node (lf 83418980840616371454885892) (lf 783712106397941788) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3154436111) (lf 7895963154052764991516) (lf 3154436111) (lf 3154436111)) (node (lf 1925315) (lf 1062947929356861476) (lf 1925315) (lf 1925315)) (node (lf 8389615675) (lf 882808891795537952) (lf 8389615675) (lf 8389615675))) (node (node (lf 102815008776339) (lf 900827139535339566) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002857885867424759956) (lf 6862972514117985091624) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 8707529810309797806088) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3260681))) (node (node (node (lf 13355786375) (lf 3227975) (lf 13355786375) (lf 13355786375)) (node (lf 106113677910161) (lf 864774701003046936) (lf 106113677910161) (lf 106113677910161)) (node (lf 139100905971869) (lf 806229004821676040) (lf 139100905971869) (lf 139100905971869)) (node (lf 15503777959) (lf 7674692288364302270476) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842263877932630150) (lf 83572547936280) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339370061833) (lf 1080969473349779520) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 1112485874916261908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1007715) (lf 6936768486617095995412) (lf 1007715) (lf 1007715))) (node (node (lf 7822230218758660702340) (lf 85771236081692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369155862660497448) (lf 7084360458003596869660) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 14027448463) (lf 936852088599216188) (lf 14027448463) (lf 14027448463)) (node (lf 1711436586065756268) (lf 8707709969688055742500) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 33537319477261) (lf 1080971125033140276) (lf 33537319477261) (lf 33537319477261)) (node (lf 2023591) (lf 864783495485456424) (lf 2023591) (lf 2023591)) (node (lf 2056411) (lf 6493992579054663139336) (lf 2056411) (lf 2056411)) (lf 3178773)))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 1138821) (lf 1138821)) (node (lf 12684861589) (lf 109964249792584) (lf 12684861589) (lf 12684861589)) (node (lf 1531963) (lf 102266124894266) (lf 1531963) (lf 1531963)) (node (lf 8523571231) (lf 5460875833932270125068) (lf 8523571231) (lf 8523571231))) (node (node (lf 92919001325703) (lf 3162463) (lf 92919001325703) (lf 92919001325703)) (node (lf 55528894275619) (lf 963857191340261406) (lf 55528894275619) (lf 55528894275619)) (node (lf 17114341567) (lf 1112467182681440268) (lf 17114341567) (lf 17114341567)) (node (lf 137454793089250) (lf 7305604285601620901902) (lf 137454793089250) (lf 137454793089250))) (node (node (lf 114909770817673) (lf 109964250185800) (lf 114909770817673) (lf 114909770817673)) (node (lf 19998818338) (lf 7084252369413516525592) (lf 19998818338) (lf 19998818338)) (node (lf 110514274869385) (lf 107762475261978) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121131093) (lf 8707583863400931000346) (lf 8121131093) (lf 8121131093))) (node (node (lf 84122774184073) (lf 1035935127954047016) (lf 84122774184073) (lf 84122774184073)) (node (lf 8855301943827497320616) (lf 756691606870229022) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839151123) (lf 5239505895649074839560) (lf 5839151123) (lf 5839151123)) (node (lf 16980484285) (lf 7674737350748855124028) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 2483101701) (lf 2483101701)) (node (lf 105014032031887) (lf 131954482479200) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026781) (lf 139649520484472) (lf 35738222026781) (lf 35738222026781)) (node (lf 59930162520101) (lf 7674512144379207122956) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1171595) (lf 3342701) (lf 1171595) (lf 1171595)) (node (lf 125906229502117) (lf 102266125287482) (lf 125906229502117) (lf 125906229502117)) (node (lf 11806208975238511067168) (lf 1112497969007476748) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9298226494919463764140) (lf 882802293517713422) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161191059) (lf 900827138058944536) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693858444) (lf 6862900449926877265948) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1646729) (lf 936847139521822752) (lf 1646729) (lf 1646729)) (node (lf 1040503) (lf 8707800036183045177370) (lf 1040503) (lf 1040503))) (node (node (lf 50029859676187) (lf 13087637600) (lf 50029859676187) (lf 50029859676187)) (node (lf 33538661720085) (lf 8855401012569777553438) (lf 33538661720085) (lf 33538661720085)) (node (lf 2007253) (lf 6936615357632695353352) (lf 2007253) (lf 2007253)) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3178813) (lf 1006706695) (lf 1006706695)) (node (lf 53330676293657) (lf 131954482544752) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100906021045) (lf 1135012667535917120) (lf 139100906021045) (lf 139100906021045)) (node (lf 16443547813) (lf 6493992581253686394892) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3449251) (lf 1171471) (lf 1171471)) (node (lf 15503515811) (lf 837768496401563700) (lf 15503515811) (lf 15503515811)) (node (lf 1597507) (lf 135802840530958) (lf 1597507) (lf 1597507)) (node (lf 1974509) (lf 7674539170375017906196) (lf 1974509) (lf 1974509))) (node (node (lf 117108257235091) (lf 878307490923020316) (lf 117108257235091) (lf 117108257235091)) (node (lf 104465417232550) (lf 810742501396086812) (lf 104465417232550) (lf 104465417232550)) (node (lf 8634058124478226382986) (lf 107763951657008) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 16980599019) (lf 891820489096871968) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618172539944263818) (lf 1035935128356700206) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1515699) (lf 9297942731852075089960) (lf 1515699) (lf 1515699)) (node (lf 14295834777) (lf 6936669400828223897608) (lf 14295834777) (lf 14295834777)) (lf 3195149))) (node (node (node (lf 13355901063) (lf 3408201) (lf 13355901063) (lf 13355901063)) (node (lf 106113677861009) (lf 711654512695427100) (lf 106113677861009) (lf 106113677861009)) (node (lf 9298023808194401697948) (lf 806241099449761800) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15504023721) (lf 1062957273595084812) (lf 15504023721) (lf 15504023721))) (node (node (lf 88520417992845) (lf 107212853870620) (lf 88520417992845) (lf 88520417992845)) (node (lf 92919941079177) (lf 1026930675867746376) (lf 92919941079177) (lf 92919941079177)) (node (lf 12027736550504451858498) (lf 891811142442729492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 2056437) (lf 8707655917696434176020) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 837756396606275614) (lf 5838675991) (lf 5838675991)) (node (lf 106114751783085) (lf 7084387479601361141788) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 108864805060659) (lf 62128917192777) (lf 62128917192777)) (node (lf 1711436585663037500) (lf 7674737337554715590692) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 103914654638235) (lf 878307492936286266) (lf 103914654638235) (lf 103914654638235)) (node (lf 3825639465) (lf 92367030583336) (lf 3825639465) (lf 3825639465)) (node (lf 16980287693) (lf 8707601867903835865096) (lf 16980287693) (lf 16980287693)) (lf 3293461))))) (node (node (node (node (node (lf 155653) (lf 3162395) (lf 155653) (lf 155653)) (node (lf 103914386186381) (lf 1080971125435793466) (lf 103914386186381) (lf 103914386186381)) (node (lf 8120705081) (lf 810743601981456430) (lf 8120705081) (lf 8120705081)) (node (lf 138553096503452) (lf 8707655911099364409352) (lf 138553096503452) (lf 138553096503452))) (node (node (lf 40133852209159) (lf 3260747) (lf 40133852209159) (lf 40133852209159)) (node (lf 864779649611399312) (lf 837755302262030364) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 4362592315) (lf 107761267302408) (lf 4362592315) (lf 4362592315)) (node (lf 16175112361) (lf 6051198666989325418510) (lf 16175112361) (lf 16175112361))) (node (node (lf 114908697059465) (lf 107213659177000) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318121808009) (lf 1144031962760986710) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489772093634) (lf 1112518860265586708) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 2023603) (lf 891820488291565588) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 1026907585788018718) (lf 14429642899) (lf 14429642899)) (node (lf 106114751783057) (lf 954848890963263516) (lf 106114751783057) (lf 106114751783057)) (node (lf 1513271053890756680) (lf 114362364092496) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 139105067180221) (lf 7674692308155511570480) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1204359) (lf 3326245) (lf 1204359) (lf 1204359)) (node (lf 2214846491) (lf 1135017070347386952) (lf 2214846491) (lf 2214846491)) (node (lf 8254873627) (lf 1135012670757371968) (lf 8254873627) (lf 8254873627)) (node (lf 6510223393) (lf 6936615359831718608908) (lf 6510223393) (lf 6510223393))) (node (node (lf 92919001325701) (lf 3375461) (lf 92919001325701) (lf 92919001325701)) (node (lf 10773348921001831055364) (lf 810740301567524904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17114325167) (lf 806232303625043980) (lf 17114325167) (lf 17114325167)) (node (lf 200119438671981) (lf 6936696425724523053070) (lf 200119438671981) (lf 200119438671981))) (node (node (lf 7674638247921714299016) (lf 125353990381668) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 97318390243469) (lf 837764098891923480) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490512009) (lf 1112503467505221658) (lf 13490512009) (lf 13490512009)) (node (lf 7852564565) (lf 7305703371390492999706) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780629) (lf 1134999473396146216) (lf 10805780629) (lf 10805780629)) (node (lf 1466419) (lf 963864888861179934) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 6493884492663606050824) (lf 14430134419) (lf 14430134419)) (node (lf 17114833137) (lf 1062963874422947920) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 10000343173) (lf 3326257) (lf 10000343173) (lf 10000343173)) (node (lf 855771900802154638) (lf 1080989267981631588) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 35738221977629) (lf 8412580084404233699374) (lf 35738221977629) (lf 35738221977629)) (node (lf 1603345246266892324) (lf 882790198755409932) (lf 1603345246266892324) (lf 1603345246266892324))) (node (node (lf 17985404941) (lf 3342703) (lf 17985404941) (lf 17985404941)) (node (lf 8412526037914533249156) (lf 131952939237488) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575585) (lf 806225706689396750) (lf 12953575585) (lf 12953575585)) (node (lf 8523669551) (lf 7305757407988951777294) (lf 8523669551) (lf 8523669551))) (node (node (lf 29138736029715) (lf 711654512359882780) (lf 29138736029715) (lf 29138736029715)) (node (lf 4228259887) (lf 711654511084814364) (lf 4228259887) (lf 4228259887)) (node (lf 1925325) (lf 846775147242684452) (lf 1925325) (lf 1925325)) (node (lf 2023639) (lf 7674584212968361459744) (lf 2023639) (lf 2023639))) (node (node (lf 50031738707987) (lf 131952938975299) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447573) (lf 837764099965665320) (lf 103916265447573) (lf 103916265447573)) (node (lf 16443416773) (lf 5682263782215928414216) (lf 16443416773) (lf 16443416773)) (lf 3416479))) (node (node (node (lf 2617368583) (lf 3375425) (lf 2617368583) (lf 2617368583)) (node (lf 10625756967207516225560) (lf 702645114417414168) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 106115557138589) (lf 1144046255204073568) (lf 106115557138589) (lf 106115557138589)) (node (lf 134705543946405) (lf 6936768482219049484300) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 87420906365063) (lf 3219847) (lf 87420906365063) (lf 87420906365063)) (node (lf 1384489) (lf 1135006071808557108) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 1112518859862933518) (lf 1630403) (lf 1630403)) (node (lf 132507057660081) (lf 7305631310497920057364) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516071190661) (lf 963877533110681628) (lf 99516071190661) (lf 99516071190661)) (node (lf 1450033) (lf 1080958479038808092) (lf 1450033) (lf 1450033)) (node (lf 1679557) (lf 1112503468981616688) (lf 1679557) (lf 1679557)) (node (lf 17114816699) (lf 8707800039481580060704) (lf 17114816699) (lf 17114816699))) (node (node (lf 18143888236557) (lf 878304193998700596) (lf 18143888236557) (lf 18143888236557)) (node (lf 1564851) (lf 9297969753449839362088) (lf 1564851) (lf 1564851)) (node (lf 14362935448) (lf 6051252706886319079432) (lf 14362935448) (lf 14362935448)) (lf 3162383)))) (node (node (node (node (lf 286727) (lf 3293467) (lf 286727) (lf 286727)) (node (lf 103914654638229) (lf 107215269396544) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526453) (lf 837768498280611892) (lf 12953526453) (lf 12953526453)) (node (lf 8523620443) (lf 8707709954294892953608) (lf 8523620443) (lf 8523620443))) (node (node (lf 9740205143286557491204) (lf 3211601) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 319523) (lf 85771571429404) (lf 319523) (lf 319523)) (node (lf 4228341807) (lf 891787500996575240) (lf 4228341807) (lf 4228341807)) (node (lf 131956832239784) (lf 7674512145478718750734) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 88520417976457) (lf 107214061830190) (lf 88520417976457) (lf 88520417976457)) (node (lf 11342749833) (lf 138548129792096) (lf 11342749833) (lf 11342749833)) (node (lf 8486466157489704943750) (lf 1112479278249050138) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1859795) (lf 8707754996888236507156) (lf 1859795) (lf 1859795))) (node (node (lf 1253401) (lf 107213927809064) (lf 1253401) (lf 1253401)) (node (lf 97318390276241) (lf 9371909845535072895004) (lf 97318390276241) (lf 97318390276241)) (node (lf 941365585509941392) (lf 129755526881388) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16980549821) (lf 1062957276011003952) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1335443) (lf 3506473) (lf 1335443) (lf 1335443)) (node (lf 2080595983) (lf 1026938372113596502) (lf 2080595983) (lf 2080595983)) (node (lf 855787295844221082) (lf 1144031964640034902) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6778806307) (lf 8707502790911056789516) (lf 6778806307) (lf 6778806307))) (node (node (lf 6198790635083801870468) (lf 3359079) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 99517145063587) (lf 92368641196072) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356162593) (lf 1112485874379390988) (lf 35738356162593) (lf 35738356162593)) (node (lf 139104396091621) (lf 8707583856803861233678) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 131951059927107) (lf 1204243) (lf 1204243)) (node (lf 130304007577741) (lf 8855220865286147522584) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912455598217) (lf 806241101060374560) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980549845) (lf 7674692296060883664922) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805780617) (lf 107214062059566) (lf 10805780617) (lf 10805780617)) (node (lf 417811) (lf 1144008873956327454) (lf 417811) (lf 417811)) (node (lf 1531287650685304852) (lf 7674476113383164837896) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 17047716080))) (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 53328528793629) (lf 1135032463510175844) (lf 53328528793629) (lf 53328528793629)) (node (lf 11658630518499585720348) (lf 864790090944610356) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 130307497681093) (lf 6051252709085342334988) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 95118293082253) (lf 3391859) (lf 95118293082253) (lf 95118293082253)) (node (lf 3154452519) (lf 837765197866680366) (lf 3154452519) (lf 3154452519)) (node (lf 12953559217) (lf 1112477078420455438) (lf 12953559217) (lf 12953559217)) (node (lf 1648386740367179822) (lf 936856484162699278) (lf 1648386740367179822) (lf 1648386740367179822))) (node (node (lf 83418980732527781374738436) (lf 756690503801831452) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719375) (lf 6862945485923151052828) (lf 3288719375) (lf 3288719375)) (node (lf 1925327) (lf 135802840711204) (lf 1925327) (lf 1925327)) (node (lf 2056315) (lf 7305703374689027883040) (lf 2056315) (lf 2056315))) (node (node (lf 10404369013426366930962) (lf 139651064365182) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 134702859460773) (lf 94569275260968) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134471) (lf 882786899952041992) (lf 14430134471) (lf 14430134471)) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 106113677910173) (lf 783709907710230552) (lf 106113677910173) (lf 106113677910173)) (node (lf 139101174472861) (lf 806222407751811080) (lf 139101174472861) (lf 139101174472861)) (node (lf 6912794663) (lf 8707655913298387664908) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938911367) (lf 3441021) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339370061861) (lf 1135009370343440442) (lf 31339370061861) (lf 31339370061861)) (node (lf 8412670172896167502018) (lf 1112477078823108628) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16174948529) (lf 882795696850501652) (lf 16174948529) (lf 16174948529))) (node (node (lf 6641530511650192507012) (lf 1035935127148740636) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 62126769446953) (lf 7084333436405832597532) (lf 62126769446953) (lf 62126769446953)) (node (lf 1679501) (lf 107764756963388) (lf 1679501) (lf 1679501)) (node (lf 2072701) (lf 8707655926492527198244) (lf 2072701) (lf 2072701))) (node (node (lf 33537051025421) (lf 1026919680415924276) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 9297996775047603634216) (lf 1564823) (lf 1564823)) (node (lf 1007707) (lf 7305631303900850290696) (lf 1007707) (lf 1007707)) (lf 3293455)))) (node (node (node (node (lf 548899) (lf 3277089) (lf 548899) (lf 548899)) (node (lf 12684894365) (lf 1135014321366990912) (lf 12684894365) (lf 12684894365)) (node (lf 12953526425) (lf 1080962878159061044) (lf 12953526425) (lf 12953526425)) (node (lf 8523620383) (lf 7674737322161552801800) (lf 8523620383) (lf 8523620383))) (node (node (lf 84122371432583) (lf 3342673) (lf 84122371432583) (lf 84122371432583)) (node (lf 1017911383462019235) (lf 94568604368926) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 12953575611) (lf 1062947927477813256) (lf 12953575611) (lf 12953575611)) (node (lf 131956697792680) (lf 6493947546356924235790) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 114909770817677) (lf 107214867136570) (lf 114909770817677) (lf 114909770817677)) (node (lf 12416524425) (lf 6198808653873847435288) (lf 12416524425) (lf 12416524425)) (node (lf 180325276262408) (lf 1112492472388780058) (lf 180325276262408) (lf 180325276262408)) (node (lf 2007157) (lf 882793498229866522) (lf 2007157) (lf 2007157))) (node (node (lf 18143619751945) (lf 900827139132686376) (lf 18143619751945) (lf 18143619751945)) (node (lf 132503030833297) (lf 1144000075715772444) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080978823225868432) (lf 1112503470458011718) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16980549869) (lf 891820490975920188) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1089541) (lf 3244331) (lf 1089541) (lf 1089541)) (node (lf 88521357582479) (lf 125353654517856) (lf 88521357582479) (lf 88521357582479)) (node (lf 1126004372998078618) (lf 139649520484448) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 6936642381429482881036) (lf 15504007331) (lf 15504007331))) (node (node (lf 7379454317793767399558) (lf 3195245) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 95119098552453) (lf 1134999474738790440) (lf 95119098552453) (lf 95119098552453)) (node (lf 96716463925156082222497824) (lf 107761535737868) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 9298240007368016167084) (lf 7305649321597894688782) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 82814444134824463330082835) (lf 139651064135806) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 130304812884109) (lf 6198817663272125448220) (lf 130304812884109) (lf 130304812884109)) (node (lf 1712329) (lf 107762877915168) (lf 1712329) (lf 1712329)) (node (lf 16443416757) (lf 1062957274534608922) (lf 16443416757) (lf 16443416757))) (node (node (lf 1269787) (lf 107214867365946) (lf 1269787) (lf 1269787)) (node (lf 1466515) (lf 6862999530218191224862) (lf 1466515) (lf 1466515)) (node (lf 14295916741) (lf 5903597689503081414664) (lf 14295916741) (lf 14295916741)) (lf 17047617728))) (node (node (node (lf 13221798021) (lf 3359035) (lf 13221798021) (lf 13221798021)) (node (lf 35736342732825) (lf 126456924405862) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115557187765) (lf 1135009369001033786) (lf 106115557187765) (lf 106115557187765)) (node (lf 15906676933) (lf 7305631306099873546252) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 3375481) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11745435815) (lf 1080959577745129518) (lf 11745435815) (lf 11745435815)) (node (lf 12953526433) (lf 1112485874513608718) (lf 12953526433) (lf 12953526433)) (node (lf 7583965233) (lf 6051225691885624573972) (lf 7583965233) (lf 7583965233))) (node (node (lf 83418980840616371656237060) (lf 878297595318222876) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 97318524477583) (lf 756690505747988508) (lf 97318524477583) (lf 97318524477583)) (node (lf 1925339) (lf 846775148047990832) (lf 1925339) (lf 1925339)) (node (lf 8523833435) (lf 7305757417884556427296) (lf 8523833435) (lf 8523833435))) (node (node (lf 120409073901723) (lf 963877534318641198) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002839869819446395028) (lf 7084333443002902364200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150857) (lf 5903651732698609958920) (lf 14430150857) (lf 14430150857)) (lf 3293449))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 88521223381137) (lf 963853892805378072) (lf 88521223381137) (lf 88521223381137)) (node (lf 139100905906333) (lf 1112473779482869768) (lf 139100905906333) (lf 139100905906333)) (node (lf 1108012517094375590) (lf 8707709956493916209164) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 7600842271574581174410) (lf 107212585435160) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 10920724719606218145828) (lf 105562780926016) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 8412670172895966150788) (lf 846775146168942612) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1007699) (lf 882802293920366612) (lf 1007699) (lf 1007699))) (node (node (lf 7822230220957683957892) (lf 107212853674012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1369155863667154990) (lf 810733701276532764) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 13893165199) (lf 1112503469786923068) (lf 13893165199) (lf 13893165199)) (node (lf 14020088513050675347516) (lf 891820489365307428) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 33537050976269) (lf 107214464286772) (lf 33537050976269) (lf 33537050976269)) (node (lf 2023575) (lf 9298023796645367906344) (lf 2023575) (lf 2023575)) (node (lf 1794203) (lf 882795696045195272) (lf 1794203) (lf 1794203)) (lf 3195157)))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 1204357) (lf 1204357)) (node (lf 12684861581) (lf 1026930679290298440) (lf 12684861581) (lf 12684861581)) (node (lf 4228358203) (lf 1080966176693944378) (lf 4228358203) (lf 4228358203)) (node (lf 8523538463) (lf 5682236762817187397644) (lf 8523538463) (lf 8523538463))) (node (node (lf 110511187370119) (lf 3277151) (lf 110511187370119) (lf 110511187370119)) (node (lf 55528894308389) (lf 86871083057182) (lf 55528894308389) (lf 55528894308389)) (node (lf 12819325103) (lf 806225706555179020) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 7674539167076483022862) (lf 1941613) (lf 1941613))) (node (node (lf 114910844559497) (lf 116561319952468) (lf 114910844559497) (lf 114910844559497)) (node (lf 19998916654) (lf 8855139800492854706200) (lf 19998916654) (lf 19998916654)) (node (lf 14027399367) (lf 135802840629274) (lf 14027399367) (lf 14027399367)) (node (lf 8121131061) (lf 882795697253154842) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805780631) (lf 1080956277062393896) (lf 10805780631) (lf 10805780631)) (node (lf 8855234388183685070992) (lf 9297915704756752678942) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430150867) (lf 5460866824533992112136) (lf 14430150867) (lf 14430150867)) (node (lf 2089087) (lf 8707755018878469062716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 1409392645) (lf 1409392645)) (node (lf 7010483411371519295630) (lf 13087211616) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311931) (lf 7084360467899201519662) (lf 68723839311931) (lf 68723839311931)) (node (lf 64328745918501) (lf 8707529812508821061644) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 1269899) (lf 3162479) (lf 1269899) (lf 1269899)) (node (lf 125906229436549) (lf 105564660170816) (lf 125906229436549) (lf 125906229436549)) (node (lf 11806208974138999439392) (lf 936847138179645452) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 9298240007367613317292) (lf 7305703364793423233038) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403111059) (lf 107212585041944) (lf 10403111059) (lf 10403111059)) (node (lf 1062952877965025420) (lf 7379409283991684235292) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 22146662466) (lf 1112503467907874848) (lf 22146662466) (lf 22146662466)) (node (lf 974951) (lf 6493992592248802672672) (lf 974951) (lf 974951))) (node (node (lf 32437539397651) (lf 125355869429860) (lf 32437539397651) (lf 32437539397651)) (node (lf 93091568025198314593337380) (lf 1080950779504492574) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745045) (lf 882783601417109512) (lf 1745045) (lf 1745045)) (lf 3227907))) (node (node (node (lf 1543577607) (lf 3195197) (lf 1543577607) (lf 1543577607)) (node (lf 10625612834976808796184) (lf 1135039060579942512) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 103916399599773) (lf 9372026958916594040896) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369543845) (lf 882795696313630732) (lf 15369543845) (lf 15369543845))) (node (node (lf 148436083138566) (lf 3473785) (lf 148436083138566) (lf 148436083138566)) (node (lf 11745419399) (lf 864790094165835828) (lf 11745419399) (lf 11745419399)) (node (lf 581699) (lf 891811142040076302) (lf 581699) (lf 581699)) (node (lf 16175177937) (lf 8707556838504631844884) (lf 16175177937) (lf 16175177937))) (node (node (lf 117108525670547) (lf 900805696709787676) (lf 117108525670547) (lf 117108525670547)) (node (lf 96768768655502) (lf 837764099160358940) (lf 96768768655502) (lf 96768768655502)) (node (lf 14027432133) (lf 135802840809520) (lf 14027432133) (lf 14027432133)) (node (lf 16980599003) (lf 936856485370658848) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618171440365453450) (lf 1080959577409585198) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564857) (lf 6862999535715749363752) (lf 1564857) (lf 1564857)) (node (lf 14363033800) (lf 882790198486974472) (lf 14363033800) (lf 14363033800)) (lf 3244301))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 725166411895472272) (lf 756690508969213980) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 9298023808194401632412) (lf 1112485874110955528) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16175128777) (lf 7674737324360576057356) (lf 16175128777) (lf 16175128777))) (node (node (lf 97316511015053) (lf 86871083409438) (lf 97316511015053) (lf 97316511015053)) (node (lf 11342766245) (lf 1035937875122503752) (lf 11342766245) (lf 11342766245)) (node (lf 12027664485213765386246) (lf 1112497969544347668) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 2007267) (lf 882808890990231572) (lf 2007267) (lf 2007267))) (node (node (lf 84023517438318590189256710) (lf 878307491057238046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 97318524526737) (lf 837755299040804892) (lf 97318524526737) (lf 97318524526737)) (node (lf 1513271053890756680) (lf 108864805953606) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16980599021) (lf 8707755005684329529380) (lf 16980599021) (lf 16980599021))) (node (node (lf 10805813403) (lf 900827140340645946) (lf 10805813403) (lf 10805813403)) (node (lf 3825639449) (lf 1134999473396383784) (lf 3825639449) (lf 3825639449)) (node (lf 16980287645) (lf 6936768480020026228744) (lf 16980287645) (lf 16980287645)) (lf 3227927))))) (node (node (node (node (node (lf 286725) (lf 3195163) (lf 286725) (lf 286725)) (node (lf 10537361549) (lf 1135014320964337722) (lf 10537361549) (lf 10537361549)) (node (lf 3825541145) (lf 864786797510000686) (lf 3825541145) (lf 3825541145)) (node (lf 1135026967093543068) (lf 882808890184925192) (lf 1135026967093543068) (lf 1135026967093543068))) (node (node (lf 40134925950983) (lf 3293515) (lf 40134925950983) (lf 40134925950983)) (node (lf 1335331) (lf 864776900026302492) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 135802840481800) (lf 4362592303) (lf 4362592303)) (node (lf 15369576617) (lf 6493920524759159963662) (lf 15369576617) (lf 15369576617))) (node (node (lf 97317584773263) (lf 11543904323) (lf 97317584773263) (lf 97317584773263)) (node (lf 11879653541) (lf 126453501706336) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 806232304564568090) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2056419) (lf 936856484565352468) (lf 2056419) (lf 2056419))) (node (node (lf 10671546503) (lf 1035935127282958366) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607919) (lf 9298113862040845713436) (lf 132504104607919) (lf 132504104607919)) (node (lf 132505178595473) (lf 114362363600976) (lf 132505178595473) (lf 132505178595473)) (node (lf 16980598973) (lf 8707709976285125509168) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 1335431) (lf 3375401) (lf 1335431) (lf 1335431)) (node (lf 2214846487) (lf 1144024269602144328) (lf 2214846487) (lf 2214846487)) (node (lf 94905178124558541550665754) (lf 1144024268058640456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556703776) (lf 882783601685544972) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 92919001391241) (lf 3391845) (lf 92919001391241) (lf 92919001391241)) (node (lf 10773348927598900822020) (lf 837761899331797032) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 17114325151) (lf 1112477078286237708) (lf 17114325151) (lf 17114325151)) (node (lf 200119438647396) (lf 882793497424560142) (lf 200119438647396) (lf 200119438647396))) (node (node (lf 7674638256168252850316) (lf 125357412974692) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 130304007577765) (lf 864785696656195608) (lf 130304007577765) (lf 130304007577765)) (node (lf 13490512009) (lf 1062947928685772826) (lf 13490512009) (lf 13490512009)) (node (lf 7852564533) (lf 7674638252865355120666) (lf 7852564533) (lf 7852564533))) (node (node (lf 101715094446217) (lf 1135014319756378152) (lf 101715094446217) (lf 101715094446217)) (node (lf 434227) (lf 94568603975710) (lf 434227) (lf 434227)) (node (lf 8043744303020015894674) (lf 6936606350433440595976) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17114833089) (lf 8707800060372300988486) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 855771350710796430) (lf 125353654681700) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 68723839311925) (lf 1080959575597514798) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906676963) (lf 7305604284502109274124) (lf 15906676963) (lf 15906676963))) (node (node (lf 147336437276676) (lf 3457393) (lf 147336437276676) (lf 147336437276676)) (node (lf 8412526040113556504708) (lf 11543904376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557171361) (lf 806229005224329230) (lf 106115557171361) (lf 106115557171361)) (node (lf 201219084517478) (lf 7674692289463813898254) (lf 201219084517478) (lf 201219084517478))) (node (node (lf 29139004497941) (lf 711654507528044572) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288719375) (lf 9371657643955939688476) (lf 3288719375) (lf 3288719375)) (node (lf 1679499) (lf 107763145793572) (lf 1679499) (lf 1679499)) (node (lf 206716307161204) (lf 8707601881097975398432) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10404224882845128286226) (lf 131954482970736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716973625493) (lf 864785697729937448) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295802005) (lf 5903624711100845686792) (lf 14295802005) (lf 14295802005)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 3408193) (lf 4764852231) (lf 4764852231)) (node (lf 10625756967207516209176) (lf 711652313672171544) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 139101174472885) (lf 98415686901772) (lf 139101174472885) (lf 139101174472885)) (node (lf 9003074083391570215076) (lf 882802293383495692) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 96216999387271) (lf 3375485) (lf 96216999387271) (lf 96216999387271)) (node (lf 26940786663461) (lf 864793392700719162) (lf 26940786663461) (lf 26940786663461)) (node (lf 1728707) (lf 806229005626982420) (lf 1728707) (lf 1728707)) (node (lf 1974481) (lf 7674566191972782178324) (lf 1974481) (lf 1974481))) (node (node (lf 117108257235077) (lf 107212853477404) (lf 117108257235077) (lf 117108257235077)) (node (lf 35737416622121) (lf 1135001674567352348) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906480325) (lf 1062947930162167856) (lf 15906480325) (lf 15906480325)) (node (lf 16846250171) (lf 6936768495413189017636) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537319477275) (lf 878307492533633076) (lf 33537319477275) (lf 33537319477275)) (node (lf 1466535) (lf 7084387486198430908456) (lf 1466535) (lf 1466535)) (node (lf 14228717720) (lf 6493974564656153624584) (lf 14228717720) (lf 14228717720)) (lf 3211535)))) (node (node (node (node (lf 548871) (lf 3326235) (lf 548871) (lf 548871)) (node (lf 10805813397) (lf 1026926277485690944) (lf 10805813397) (lf 10805813397)) (node (lf 12416622761) (lf 864790096044884020) (lf 12416622761) (lf 12416622761)) (node (lf 6510305311) (lf 891820487486259208) (lf 6510305311) (lf 6510305311))) (node (node (lf 9740205152082650513412) (lf 3244369) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 811043) (lf 1080949682140479516) (lf 811043) (lf 811043)) (node (lf 8523341883) (lf 1112497968739041288) (lf 8523341883) (lf 8523341883)) (node (lf 1080990369708572840) (lf 8707529813608332689422) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 97316510998665) (lf 98965711314996) (lf 97316510998665) (lf 97316510998665)) (node (lf 101716705222793) (lf 139647641436256) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 806241100657721370) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 8707800032884510294036) (lf 1859763) (lf 1859763))) (node (node (lf 18143619768341) (lf 878297596123529256) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833321) (lf 1080949679992864796) (lf 132503030833321) (lf 132503030833321)) (node (lf 8855378520966094717072) (lf 129755526389868) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2072813) (lf 7674737344151785357360) (lf 2072813) (lf 2072813)))) (node (node (node (lf 1597587) (lf 3522857) (lf 1597587) (lf 1597587)) (node (lf 88521357615255) (lf 1035945575126450262) (lf 88521357615255) (lf 88521357615255)) (node (lf 1126004373065261234) (lf 125355869110368) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 15504023779) (lf 5903624713299868942348) (lf 15504023779) (lf 15504023779))) (node (node (lf 7379382255801213173892) (lf 3408231) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413499043) (lf 1026913083681701928) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222010417) (lf 846775145632071692) (lf 35738222010417) (lf 35738222010417)) (node (lf 139104396091565) (lf 6493992582353198022670) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1543675923) (lf 131954482741360) (lf 1543675923) (lf 1543675923)) (node (lf 103915460010125) (lf 810731503863889944) (lf 103915460010125) (lf 103915460010125)) (node (lf 1646789) (lf 846775146974248992) (lf 1646789) (lf 1646789)) (node (lf 16980549813) (lf 8707709964190497603610) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416458905) (lf 98967589773364) (lf 12416458905) (lf 12416458905)) (node (lf 1482931) (lf 7822203200455068467230) (lf 1482931) (lf 1482931)) (node (lf 186924762046484) (lf 8707493781512778776584) (lf 186924762046484) (lf 186924762046484)) (lf 139654890127552))) (node (node (node (lf 13221601413) (lf 3408183) (lf 13221601413) (lf 13221601413)) (node (lf 35736342749209) (lf 1144039659006836836) (lf 35736342749209) (lf 35736342749209)) (node (lf 11658900736126696767516) (lf 1135006070466150452) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 130307497681061) (lf 6493974566855176880140) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 112711552966797) (lf 3424627) (lf 112711552966797) (lf 112711552966797)) (node (lf 6912548903) (lf 864786795630952494) (lf 6912548903) (lf 6912548903)) (node (lf 12953559201) (lf 806234502782550030) (lf 12953559201) (lf 12953559201)) (node (lf 1974385) (lf 1062957273729302542) (lf 1974385) (lf 1974385))) (node (node (lf 83418980840616371656237074) (lf 878294296783290396) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516143) (lf 7084306414808068325404) (lf 516143) (lf 516143)) (node (lf 1695883) (lf 891811143516471332) (lf 1695883) (lf 1695883)) (node (lf 8523849851) (lf 7674638256163890004000) (lf 8523849851) (lf 8523849851))) (node (node (lf 10404369013426501148690) (lf 878300895061114926) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 6936804533563976614036) (lf 1135001675372658728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 7305577260705321746440) (lf 14430134423) (lf 14430134423)) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 88521357598865) (lf 810731505474502680) (lf 88521357598865) (lf 88521357598865)) (node (lf 103915996946589) (lf 1112467182413004808) (lf 103915996946589) (lf 103915996946589)) (node (lf 13208400238163494748198) (lf 882808890453360652) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26940786647049) (lf 105562780729408) (lf 26940786647049) (lf 26940786647049)) (node (lf 7822338331541218279556) (lf 806234503185203220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1007733) (lf 7674584206371291693076) (lf 1007733) (lf 1007733))) (node (node (lf 7822122132367603810436) (lf 1080949679992627228) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1369129474381430824) (lf 8855220867485170778140) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15906480269) (lf 135802840907836) (lf 15906480269) (lf 15906480269)) (node (lf 68727732019261) (lf 882808892063973412) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 18143888187405) (lf 1026927929504596020) (lf 18143888187405) (lf 18143888187405)) (node (lf 2023615) (lf 9371783751342576058408) (lf 2023615) (lf 2023615)) (node (lf 745499) (lf 7674566185375712411656) (lf 745499) (lf 745499)) (lf 3326223)))) (node (node (node (node (lf 9518817198302440767492) (lf 3293473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 103914386137229) (lf 1144021520621748288) (lf 103914386137229) (lf 103914386137229)) (node (lf 12416524441) (lf 1135006073687605300) (lf 12416524441) (lf 12416524441)) (node (lf 8523571287) (lf 8707754990291166740488) (lf 8523571287) (lf 8523571287))) (node (node (lf 92918464454791) (lf 3391829) (lf 92918464454791) (lf 92918464454791)) (node (lf 1351717) (lf 783713206245113886) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 1112518859460280328) (lf 12953575599) (lf 12953575599)) (node (lf 15906726115) (lf 6936669404126758780942) (lf 15906726115) (lf 15906726115))) (node (node (lf 114910844559501) (lf 105562780491840) (lf 114910844559501) (lf 114910844559501)) (node (lf 6789194545579406164104) (lf 774704908015468568) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13490512069) (lf 107762474704922) (lf 13490512069) (lf 13490512069)) (node (lf 8389599349) (lf 7305631313796454940698) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428900450345598996) (lf 963877533915988008) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751733905) (lf 6641584558137745408030) (lf 106114751733905) (lf 106114751733905)) (node (lf 5839167571) (lf 1062958375723958342) (lf 5839167571) (lf 5839167571)) (node (lf 139104664527037) (lf 936856487249707068) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 872488965) (lf 3260715) (lf 872488965) (lf 872488965)) (node (lf 105014166282383) (lf 126456924258400) (lf 105014166282383) (lf 105014166282383)) (node (lf 1548349) (lf 131952939040880) (lf 1548349) (lf 1548349)) (node (lf 8634112179769926238370) (lf 882786900220477452) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7379454317793767399556) (lf 3244397) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 125905692598437) (lf 95669055520814) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806208975238779568176) (lf 135802840514572) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 8855504637150434525356) (lf 8707601871202370748430) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10134659219) (lf 107213927677976) (lf 10134659219) (lf 10134659219)) (node (lf 846773498580074636) (lf 774706007795548188) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027399305) (lf 135802840678432) (lf 14027399305) (lf 14027399305)) (node (lf 1135041811574325428) (lf 7674737332057157451802) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 17044376608787) (lf 107215270019136) (lf 17044376608787) (lf 17044376608787)) (node (lf 1482805) (lf 7379508364282998194206) (lf 1482805) (lf 1482805)) (node (lf 14295916693) (lf 6051171642093026263048) (lf 14295916693) (lf 14295916693)) (lf 16913400000))) (node (node (node (lf 7231862348606289805445) (lf 3440955) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 53328528777241) (lf 1135033563021803622) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557187757) (lf 8855401031261475225664) (lf 106115557187757) (lf 106115557187757)) (node (lf 15906676901) (lf 7674566187574735667212) (lf 15906676901) (lf 15906676901))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11342766215) (lf 95667176276014) (lf 11342766215) (lf 11342766215)) (node (lf 12953460897) (lf 846775145766289422) (lf 12953460897) (lf 12953460897)) (node (lf 62129722499121) (lf 6493947549655459119124) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 86321931657363) (lf 810733699330375708) (lf 86321931657363) (lf 86321931657363)) (node (lf 105015240155279) (lf 756690507358601244) (lf 105015240155279) (lf 105015240155279)) (node (lf 1794187) (lf 107763951099952) (lf 1794187) (lf 1794187)) (node (lf 8523833403) (lf 7674692299359418548256) (lf 8523833403) (lf 8523833403))) (node (node (lf 6862900449933387776138) (lf 107214061436974) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9002857884217955877012) (lf 8855220874082240544808) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150809) (lf 6051225685288554807304) (lf 14430150809) (lf 14430150809)) (lf 3326217))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 106113677893785) (lf 83572548173848) (lf 106113677893785) (lf 106113677893785)) (node (lf 7084401006900703232156) (lf 806232303356608520) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16175128805) (lf 891820487754694668) (lf 16175128805) (lf 16175128805))) (node (node (lf 7600842271574514024582) (lf 85771571781660) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 10920724715757726105608) (lf 1135012668878323776) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1630279) (lf 107764153221140) (lf 1630279) (lf 1630279)) (node (lf 111830139851395718072385586) (lf 7305703368091958116372) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7822230220957885309060) (lf 1135014318951071772) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1369155863667154984) (lf 8855247889082935050268) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 114363102445710) (lf 1062952878165819452) (lf 114363102445710) (lf 114363102445710)) (node (lf 1711436586065756220) (lf 936856485639094308) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 88521223397525) (lf 1135014320561684532) (lf 88521223397525) (lf 88521223397525)) (node (lf 9076653869361316282518) (lf 9371810772940340330536) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14698569883) (lf 7305649318299359805448) (lf 14698569883) (lf 14698569883)) (lf 3227925)))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 1335429) (lf 1335429)) (node (lf 6936696433977169445004) (lf 1035937878545055816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4094124059) (lf 1135009372222488634) (lf 4094124059) (lf 4094124059)) (node (lf 1576312652178309150) (lf 5903597691702104670220) (lf 1576312652178309150) (lf 1576312652178309150))) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 55528088969221) (lf 1080950781652107294) (lf 55528088969221) (lf 55528088969221)) (node (lf 12819325087) (lf 1112470481216372748) (lf 12819325087) (lf 12819325087)) (node (lf 68727060930661) (lf 8707556835206096961550) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114910844690577) (lf 117660831580246) (lf 114910844690577) (lf 114910844690577)) (node (lf 19998916642) (lf 8855148807692109463576) (lf 19998916642) (lf 19998916642)) (node (lf 14027399367) (lf 891811142845382682) (lf 14027399367) (lf 14027399367)) (node (lf 8389566565) (lf 7674584209669826576410) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893321) (lf 1080971124227833896) (lf 10268893321) (lf 10268893321)) (node (lf 8855301943827497320592) (lf 783720903766032414) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14698586323) (lf 5682227753418909384712) (lf 14698586323) (lf 14698586323)) (node (lf 1040507) (lf 8707800054874742849596) (lf 1040507) (lf 1040507)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 2483134469) (lf 2483134469)) (node (lf 720663361889681550) (lf 139651063988320) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 33539064504349) (lf 8855247898978539700270) (lf 33539064504349) (lf 33539064504349)) (node (lf 1603345246266892386) (lf 5903651734897633214476) (lf 1603345246266892386) (lf 1603345246266892386))) (node (node (lf 1155085) (lf 3211631) (lf 1155085) (lf 1155085)) (node (lf 6641602578041397330052) (lf 109962706681928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953575613) (lf 1112503466565697548) (lf 12953575613) (lf 12953575613)) (node (lf 8523751527) (lf 7674638246268285353998) (lf 8523751527) (lf 8523751527))) (node (node (lf 14161240211) (lf 1026904287253135384) (lf 14161240211) (lf 14161240211)) (node (lf 1062952877763625100) (lf 7895918118056491204636) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1695949) (lf 1062947929088426016) (lf 1695949) (lf 1695949)) (node (lf 974935) (lf 6936714450018637217824) (lf 974935) (lf 974935))) (node (node (lf 50031738724379) (lf 125357413204068) (lf 50031738724379) (lf 50031738724379)) (node (lf 93091568025198314593337364) (lf 9372026940224896368670) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416773) (lf 7305550239107557474312) (lf 16443416773) (lf 16443416773)) (lf 3260675))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (node (lf 10625756950164884652056) (lf 1144046259834699888) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100906021037) (lf 8855401035659521736776) (lf 139100906021037) (lf 139100906021037)) (node (lf 134706081079493) (lf 7305649320498383061004) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 148437156880390) (lf 3506553) (lf 148437156880390) (lf 148437156880390)) (node (lf 15503581351) (lf 900818891184865332) (lf 15503581351) (lf 15503581351)) (node (lf 680003) (lf 936847138313863182) (lf 680003) (lf 680003)) (node (lf 16175177905) (lf 6051252713483388846100) (lf 16175177905) (lf 16175177905))) (node (node (lf 86321931657349) (lf 900827138327379996) (lf 86321931657349) (lf 86321931657349)) (node (lf 104465417232526) (lf 864785696924631068) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712333) (lf 891811144321777712) (lf 1712333) (lf 1712333)) (node (lf 16980598971) (lf 1062957274937262112) (lf 16980598971) (lf 16980598971))) (node (node (lf 8043618172539877081226) (lf 1080971124630487086) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1515687) (lf 7084360464600666636328) (lf 1515687) (lf 1515687)) (node (lf 117661972889752) (lf 7305604282303086018568) (lf 117661972889752) (lf 117661972889752)) (lf 3260685))) (node (node (node (lf 7305658333200028598407) (lf 3490121) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 864779649745649816) (lf 94568470151196) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9298010295745849426076) (lf 846775145363636232) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16175128745) (lf 8707754992490189996044) (lf 16175128745) (lf 16175128745))) (node (node (lf 114908697059469) (lf 86871082819614) (lf 114908697059469) (lf 114908697059469)) (node (lf 97318121824393) (lf 109960827437128) (lf 97318121824393) (lf 97318121824393)) (node (lf 12027736542807803314182) (lf 936847138716516372) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2007251) (lf 7305757411287486660628) (lf 2007251) (lf 2007251))) (node (node (lf 10671562903) (lf 900827138461597726) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 864776896805077020) (lf 132503030849709) (lf 132503030849709)) (node (lf 184724396580936) (lf 108864805462086) (lf 184724396580936) (lf 184724396580936)) (node (lf 2072827) (lf 8707800041680603316260) (lf 2072827) (lf 2072827))) (node (node (lf 86322065875085) (lf 107214866743354) (lf 86322065875085) (lf 86322065875085)) (node (lf 8120639541) (lf 1134999473396580392) (lf 8120639541) (lf 8120639541)) (node (lf 138553096569036) (lf 882802293115060232) (lf 138553096569036) (lf 138553096569036)) (lf 3375385))))) (node (node (node (node (node (lf 548869) (lf 3244315) (lf 548869) (lf 548869)) (node (lf 12684861595) (lf 900827140743299136) (lf 12684861595) (lf 12684861595)) (node (lf 8120639529) (lf 95669055127598) (lf 8120639529) (lf 8120639529)) (node (lf 138552693850268) (lf 7305757404690416893960) (lf 138552693850268) (lf 138552693850268))) (node (node (lf 40134926082057) (lf 3342667) (lf 40134926082057) (lf 40134926082057)) (node (lf 2617548835) (lf 954848892573876252) (lf 2617548835) (lf 2617548835)) (node (lf 4362592287) (lf 891787497708085256) (lf 4362592287) (lf 4362592287)) (node (lf 16174882985) (lf 6936642382528994508814) (lf 16174882985) (lf 16174882985))) (node (node (lf 114909770817679) (lf 13087637648) (lf 114909770817679) (lf 114909770817679)) (node (lf 101716168319113) (lf 131951059927136) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 1112477079225761818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056403) (lf 1062957274131955732) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 1080950779504255006) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849681) (lf 963856088607408156) (lf 132503030849681) (lf 132503030849681)) (node (lf 132505178546321) (lf 135803646279760) (lf 132505178546321) (lf 132505178546321)) (node (lf 16980549869) (lf 891820490170613808) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1597575) (lf 3424553) (lf 1597575) (lf 1597575)) (node (lf 2214846479) (lf 1080980471888609364) (lf 2214846479) (lf 2214846479)) (node (lf 105016045559963) (lf 1080980470345105492) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859683) (lf 7305550241306580729868) (lf 1859683) (lf 1859683))) (node (node (lf 110511187435657) (lf 3424613) (lf 110511187435657) (lf 110511187435657)) (node (lf 10773348927599102173188) (lf 864783497096069160) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1581121) (lf 806234502648332300) (lf 1581121) (lf 1581121)) (node (lf 1639378441600868452) (lf 7305631307199385174030) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 7674638256168252850312) (lf 126456924602470) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915728511117) (lf 1080958478770372632) (lf 103915728511117) (lf 103915728511117)) (node (lf 14027399365) (lf 1112518860668239898) (lf 14027399365) (lf 14027399365)) (node (lf 7852433461) (lf 8707655920994969059354) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268876937) (lf 1144021519011135528) (lf 10268876937) (lf 10268876937)) (node (lf 483379) (lf 1080958479173025822) (lf 483379) (lf 483379)) (node (lf 1744981) (lf 882782501905465352) (lf 1744981) (lf 1744981)) (lf 17114734785))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 1318945) (lf 125357412778084) (lf 1318945) (lf 1318945)) (node (lf 68723839311901) (lf 9298239972726016966702) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369789637) (lf 7674539165976971395084) (lf 15369789637) (lf 15369789637))) (node (node (lf 86321394720901) (lf 3482023) (lf 86321394720901) (lf 86321394720901)) (node (lf 8412526040113757855876) (lf 138550009004156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12953559225) (lf 1112473779885522958) (lf 12953559225) (lf 12953559225)) (node (lf 201218144911406) (lf 8707709957593427836942) (lf 201218144911406) (lf 201218144911406))) (node (node (lf 46732801155093) (lf 878288799225069596) (lf 46732801155093) (lf 46732801155093)) (node (lf 401455) (lf 6420223628153316507676) (lf 401455) (lf 401455)) (node (lf 1695939) (lf 107764153352228) (lf 1695939) (lf 1695939)) (node (lf 1693419988264583224) (lf 6936768493214165762080) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 10404368998033204142098) (lf 13087637624) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 134702591025317) (lf 94569275064360) (lf 134702591025317) (lf 134702591025317)) (node (lf 1761367) (lf 6051198663690790535176) (lf 1761367) (lf 1761367)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 88521357631641) (lf 756688309945958424) (lf 88521357631641) (lf 88521357631641)) (node (lf 106115557073053) (lf 108863664611398) (lf 106115557073053) (lf 106115557073053)) (node (lf 1892455) (lf 7305703363693911605260) (lf 1892455) (lf 1892455))) (node (node (lf 96217938927759) (lf 3391869) (lf 96217938927759) (lf 96217938927759)) (node (lf 22542605918217) (lf 102264245846074) (lf 22542605918217) (lf 22542605918217)) (node (lf 1859779) (lf 1112473780288176148) (lf 1859779) (lf 1859779)) (node (lf 1974449) (lf 8707583860102396117012) (lf 1974449) (lf 1974449))) (node (node (lf 117110136316053) (lf 1026906486276390940) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 1144008873822109724) (lf 62125695688745) (lf 62125695688745)) (node (lf 13758931085) (lf 107764756480051) (lf 13758931085) (lf 13758931085)) (node (lf 16846119099) (lf 882802294994108452) (lf 16846119099) (lf 16846119099))) (node (node (lf 15944730714125) (lf 900827139937992756) (lf 15944730714125) (lf 15944730714125)) (node (lf 1466519) (lf 837761896110571560) (lf 1466519) (lf 1466519)) (node (lf 1794139) (lf 6936696422425988169736) (lf 1794139) (lf 1794139)) (lf 3244303)))) (node (node (node (node (lf 286739) (lf 3178785) (lf 286739) (lf 286739)) (node (lf 103914654638221) (lf 1035935129564659776) (lf 103914654638221) (lf 103914654638221)) (node (lf 12416622745) (lf 963869287847215156) (lf 12416622745) (lf 12416622745)) (node (lf 8523620439) (lf 936856483760046088) (lf 8523620439) (lf 8523620439))) (node (node (lf 9740205152083657170950) (lf 3260753) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11208532131) (lf 85771571626012) (lf 11208532131) (lf 11208532131)) (node (lf 4228243487) (lf 936847137911209992) (lf 4228243487) (lf 4228243487)) (node (lf 126459139653800) (lf 5903651735997144842254) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 114908697043081) (lf 98965710725172) (lf 114908697043081) (lf 114908697043081)) (node (lf 12416589993) (lf 131951059992688) (lf 12416589993) (lf 12416589993)) (node (lf 44535120453641) (lf 1112485875318915098) (lf 44535120453641) (lf 44535120453641)) (node (lf 1728691) (lf 6051252716781923729434) (lf 1728691) (lf 1728691))) (node (node (lf 13745439023113) (lf 864783491928686632) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766673) (lf 85769960816668) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360118928) (lf 135805525327980) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16980484285) (lf 8707755012281399296048) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 88521357615247) (lf 1080981571400237142) (lf 88521357615247) (lf 88521357615247)) (node (lf 9224227824150620029082) (lf 131952938975328) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772459235) (lf 6051198665889813790732) (lf 15772459235) (lf 15772459235))) (node (node (lf 7379454313395251101828) (lf 3457383) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125906229436579) (lf 1080956279210246184) (lf 125906229436579) (lf 125906229436579)) (node (lf 35738221944865) (lf 107761535180812) (lf 35738221944865) (lf 35738221944865)) (node (lf 139104127590573) (lf 6936714440123032567822) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812111379) (lf 13087408248) (lf 1812111379) (lf 1812111379)) (node (lf 130304812884133) (lf 8855301930079440338968) (lf 130304812884133) (lf 130304812884133)) (node (lf 13490495625) (lf 107762877358112) (lf 13490495625) (lf 13490495625)) (node (lf 16443547861) (lf 891820488694218778) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393353) (lf 107214464712756) (lf 12416393353) (lf 12416393353)) (node (lf 1532083) (lf 783713203023888414) (lf 1532083) (lf 1532083)) (node (lf 1745107) (lf 5460875831733246869512) (lf 1745107) (lf 1745107)) (lf 17047716032))) (node (node (node (lf 11074183301) (lf 3424567) (lf 11074183301) (lf 11074183301)) (node (lf 53328528793625) (lf 1144039662764933220) (lf 53328528793625) (lf 53328528793625)) (node (lf 11658900734477227950108) (lf 1035926878395613236) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 125909316706469) (lf 6936696424625011425292) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 6346382602072256233604) (lf 3473779) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6912598055) (lf 900815592649981998) (lf 6912598055) (lf 6912598055)) (node (lf 106115288670369) (lf 1112479277443743758) (lf 106115288670369) (lf 106115288670369)) (node (lf 7584194641) (lf 8707754993589701623822) (lf 7584194641) (lf 7584194641))) (node (node (lf 83418980840614172431630340) (lf 94568469520412) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 385039) (lf 7822176177757792567324) (lf 385039) (lf 385039)) (node (lf 1794243) (lf 936847139790258212) (lf 1794243) (lf 1794243)) (node (lf 8389615707) (lf 8707655924293503942688) (lf 8389615707) (lf 8389615707))) (node (node (lf 102815008792731) (lf 878307492130979886) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759972) (lf 6641611585233067819048) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 7674512142180183867400) (lf 14430036119) (lf 14430036119)) (lf 3227913))) (node (node (node (lf 11208302727) (lf 3211591) (lf 11208302727) (lf 11208302727)) (node (lf 106113677910169) (lf 837753103238774808) (lf 106113677910169) (lf 106113677910169)) (node (lf 139100905971885) (lf 806225706286743560) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504007367) (lf 7305757406889440149516) (lf 15504007367) (lf 15504007367))) (node (node (lf 7600770206283894702214) (lf 3383707) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 31338833158153) (lf 1026926277821235264) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412634141899923931268) (lf 806241100255068180) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 958547) (lf 8707601874500905631764) (lf 958547) (lf 958547))) (node (node (lf 7822230220957885309074) (lf 1080971123422527516) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11216124835161333678120) (lf 6862999529118679597084) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14027448519) (lf 891816092325429308) (lf 14027448519) (lf 14027448519)) (node (lf 68727329366077) (lf 7674692301558441803812) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 33537319477269) (lf 1035935128759353396) (lf 33537319477269) (lf 33537319477269)) (node (lf 1368215) (lf 864783493874843688) (lf 1368215) (lf 1368215)) (node (lf 1794259) (lf 8707583853505326350344) (lf 1794259) (lf 1794259)) (lf 3391763)))) (node (node (node (node (lf 1106053) (lf 3326241) (lf 1106053) (lf 1106053)) (node (lf 10537312397) (lf 963880284506996808) (lf 10537312397) (lf 10537312397)) (node (lf 864792845361676440) (lf 864793394579767354) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 6107619359) (lf 8707800026287440527368) (lf 6107619359) (lf 6107619359))) (node (node (lf 110510650499207) (lf 3473749) (lf 110510650499207) (lf 110510650499207)) (node (lf 29139809902627) (lf 837756401773658142) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575583) (lf 806222408020246540) (lf 12953575583) (lf 12953575583)) (node (lf 16846266603) (lf 882790198889627662) (lf 16846266603) (lf 16846266603))) (node (node (lf 97317584773257) (lf 107215269789760) (lf 97317584773257) (lf 97317584773257)) (node (lf 3959808035) (lf 6641530511643681980440) (lf 3959808035) (lf 3959808035)) (node (lf 13490512069) (lf 107764153270298) (lf 13490512069) (lf 13490512069)) (node (lf 8121131109) (lf 7674566195271317061658) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428900450345598984) (lf 1026913083346157608) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607889) (lf 6862945487022662680606) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107619411) (lf 1062963873282097232) (lf 6107619411) (lf 6107619411)) (node (lf 16980549821) (lf 1062957276816310332) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 1409359877) (lf 1409359877)) (node (lf 87421577519247) (lf 131948912312387) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026805) (lf 1144046258291196016) (lf 35738222026805) (lf 35738222026805)) (node (lf 1876069) (lf 7305577262904345001996) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3309933) (lf 1155211) (lf 1155211)) (node (lf 125906229469349) (lf 98967590404148) (lf 125906229469349) (lf 125906229469349)) (node (lf 11806208975238779568160) (lf 891811141905858572) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9298240007368015970476) (lf 6936768483318561112078) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10403094675) (lf 864774695835664408) (lf 10403094675) (lf 10403094675)) (node (lf 1062952877965025444) (lf 6420178592157042720796) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027399305) (lf 891811143248035872) (lf 14027399305) (lf 14027399305)) (node (lf 991351) (lf 8707755000186771390490) (lf 991351) (lf 991351))) (node (node (lf 32437673631771) (lf 116561320181844) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339638464533) (lf 8855301933377975222302) (lf 31339638464533) (lf 31339638464533)) (node (lf 1745093) (lf 6493893499862860808200) (lf 1745093) (lf 1745093)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3522875) (lf 1105927) (lf 1105927)) (node (lf 53330676293661) (lf 1144040762276560998) (lf 53330676293661) (lf 53330676293661)) (node (lf 103916399665325) (lf 1080969471202164800) (lf 103916399665325) (lf 103916399665325)) (node (lf 16443547845) (lf 8707583855704349605900) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503532199) (lf 1135002773273673774) (lf 15503532199) (lf 15503532199)) (node (lf 7121298999747529801888) (lf 107764153171982) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1657386792527724592) (lf 882790199292280852) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 99516071190675) (lf 864776894858919964) (lf 99516071190675) (lf 99516071190675)) (node (lf 855780697969049742) (lf 9297915703657241051164) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925259) (lf 107764153450544) (lf 1925259) (lf 1925259)) (node (lf 17114833147) (lf 8707709967489032486944) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043492070650799079562) (lf 1026916381881040942) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 93696104730989123072213014) (lf 783718702192640040) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430052505) (lf 6493947543058389352456) (lf 14430052505) (lf 14430052505)) (lf 3178765))) (node (node (node (lf 13355835527) (lf 3375433) (lf 13355835527) (lf 13355835527)) (node (lf 106113677893777) (lf 1143997877900525592) (lf 106113677893777) (lf 106113677893777)) (node (lf 9298023808194401697964) (lf 806234502379896840) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504023753) (lf 936856484028481548) (lf 15504023753) (lf 15504023753))) (node (node (lf 79724190736521) (lf 85771571191836) (lf 79724190736521) (lf 79724190736521)) (node (lf 10920724719606218145800) (lf 109960827240520) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 56630687899719) (lf 135802840580116) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023669) (lf 7674638249566820237332) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 94568603738142) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526761) (lf 810733702887145500) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712209) (lf 1112518862949941308) (lf 1712209) (lf 1712209)) (node (lf 1711436586065690684) (lf 1062957275205697572) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 88521223397517) (lf 1144021519816441908) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543157) (lf 8855337967672552390696) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 7674584199774221926408) (lf 16846119067) (lf 16846119067)) (lf 3277077)))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 1597573) (lf 1597573)) (node (lf 1302559) (lf 1080973874818842696) (lf 1302559) (lf 1302559)) (node (lf 8254890043) (lf 105564659777600) (lf 8254890043) (lf 8254890043)) (node (lf 1576329145255411742) (lf 6051171644292049518604) (lf 1576329145255411742) (lf 1576329145255411742))) (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (node (lf 10773132748219717271556) (lf 1144001176435408926) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 17114325179) (lf 806229005090111500) (lf 17114325179) (lf 17114325179)) (node (lf 1639378441600868452) (lf 6051252710184853962766) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 6493974569610265067656) (lf 9664815200) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 163831125229602) (lf 774711505085333528) (lf 163831125229602) (lf 163831125229602)) (node (lf 114912455614601) (lf 936847139119169562) (lf 114912455614601) (lf 114912455614601)) (node (lf 8389566549) (lf 6936768489915630878746) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520954912905) (lf 92367030345768) (lf 88520954912905) (lf 88520954912905)) (node (lf 8855301943827497287824) (lf 837764099294576670) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14295916691) (lf 5903588682303826657288) (lf 14295916691) (lf 14295916691)) (node (lf 17114816703) (lf 936857587298205766) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 2483200005) (lf 2483200005)) (node (lf 855771900802187414) (lf 1035953271707844708) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 68723570860085) (lf 7084387489496965791790) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134604257418382426148) (lf 6051225687487578062860) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 147336437276676) (lf 3285391) (lf 147336437276676) (lf 147336437276676)) (node (lf 8412526040113757855906) (lf 11543904352) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115691323553) (lf 1062947927746248716) (lf 106115691323553) (lf 106115691323553)) (node (lf 7584145455) (lf 8707655914397899292686) (lf 7584145455) (lf 7584145455))) (node (node (lf 7748434236364146507923) (lf 1080947480969371672) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488437388) (lf 711654509474201628) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679555) (lf 1112518861070893088) (lf 1679555) (lf 1679555)) (node (lf 2089207) (lf 882795697655808032) (lf 2089207) (lf 2089207))) (node (node (lf 32437673615379) (lf 126456924831846) (lf 32437673615379) (lf 32437673615379)) (node (lf 93091568007182266614972436) (lf 783720904437121064) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14295802005) (lf 7674485120582419595272) (lf 14295802005) (lf 14295802005)) (lf 3318163))) (node (node (node (lf 4764803079) (lf 3309885) (lf 4764803079) (lf 4764803079)) (node (lf 87046201075363972919820312) (lf 138551552344184) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 139100906021021) (lf 9372026963314640552008) (lf 139100906021021) (lf 139100906021021)) (node (lf 134706081079461) (lf 7674584201973245181964) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 148437157003279) (lf 3539321) (lf 148437157003279) (lf 148437157003279)) (node (lf 15503515783) (lf 98965710962740) (lf 15503515783) (lf 15503515783)) (node (lf 811075) (lf 1112503466699915278) (lf 811075) (lf 811075)) (node (lf 16175177937) (lf 6936696429023057936404) (lf 16175177937) (lf 16175177937))) (node (node (lf 99516339658901) (lf 954848892238331932) (lf 99516339658901) (lf 99516339658901)) (node (lf 855780697969049742) (lf 963864888726962204) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15906513101) (lf 1112497971423395888) (lf 15906513101) (lf 15906513101)) (node (lf 17114816747) (lf 7674737335355692335136) (lf 17114816747) (lf 17114816747))) (node (node (lf 1286173) (lf 107214061633582) (lf 1286173) (lf 1286173)) (node (lf 1515671) (lf 810740298346299432) (lf 1515671) (lf 1515671)) (node (lf 14363033752) (lf 7674539163777948139528) (lf 14363033752) (lf 14363033752)) (lf 3293453))) (node (node (node (lf 1122313) (lf 3162443) (lf 1122313) (lf 1122313)) (node (lf 864779649745649808) (lf 783712106733486108) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 9298023808193998979228) (lf 107761266745352) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15503794345) (lf 8707800028486463782924) (lf 15503794345) (lf 15503794345))) (node (node (lf 88520417992841) (lf 107212988088350) (lf 88520417992841) (lf 88520417992841)) (node (lf 11879653543) (lf 1144024266179592264) (lf 11879653543) (lf 11879653543)) (node (lf 12027736550504384708614) (lf 1112503467102568468) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 2007219) (lf 7674692292762348781588) (lf 2007219) (lf 2007219))) (node (node (lf 14429659287) (lf 963877533244899358) (lf 14429659287) (lf 14429659287)) (node (lf 106114751783081) (lf 8855301932278463594524) (lf 106114751783081) (lf 106114751783081)) (node (lf 184725470322760) (lf 135802975191110) (lf 184725470322760) (lf 184725470322760)) (node (lf 16980598973) (lf 882808892869279792) (lf 16980598973) (lf 16980598973))) (node (node (lf 103914386186389) (lf 1026922978950807610) (lf 103914386186389) (lf 103914386186389)) (node (lf 4362543145) (lf 1144006672785539112) (lf 4362543145) (lf 4362543145)) (node (lf 119860996178076) (lf 7305703361494888349704) (lf 119860996178076) (lf 119860996178076)) (lf 3473689))))))
set_option maxRecDepth 524288 in
private def p39109 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1289dc5c10e2144e634986910c5a19ca89bc04506160b1a82dc4e10ac614c4023905aa26b13842ad84eca2671f34898c8e30fb144be270805309dd42de11790b6a25b14dc2c8512b9fd20dca894c06b008602aa893d0d70c05446e24b911b048544962099123a1fe06c2217c3af093a10ba890c49709ae0f7c11f511f931626d41b289aaa23b0ebc217511b87be135a88cc5bb0bf9445e401814b11c21fc288ac4af06e5444e32d82c2a223067c13d484390c2210a887c59b0e21232e46586f4a21b072c007831ca21701240fe813702e5442620e8ddea20f0094160510589c214c4845510383ca07bc76c48b39166238c44547f38f9a024647187f2811f0244000808ea20314cc2c850fd8dca156c87e50ff87d6135a87ec5270b11412637290488feb23443fa50fb825e072a44fc8d7113d43e61698358885b0ebc21650f7817201ac08180eea1eb1b942c450cb8ad602dc10890caa1e7096c878c80311c2203a877c06b01ee03c2865d0b101f2432a876c06b008203dc05750eb840a43a62f98602a1cf224c40bc861102d43962578260a1c7171430350e1883a072a86fc43b0635437627080470a5e13ba86dc3c507e943660978148a003158c80050d78eba10b286ac4e70e21434e1a2837290b7238c42d50d18826135a867c19f0159433619d8ac2a19703540258336a19315742c750c78aba412242ec8bf10b9431643087e0a18707ac06150c18b6e17fa409c8bf102542fe41e8372905f20bc470883aa17b02dc03580f701dd42ee2708567009a196c27750b9817642de09b900aa16b02e403580ff01dd42ce0f880c2a16315ac05c80f9215f084406850ad806a0302855c841112142a618380b0a14f079c82e50a5876a0b0a851c035011920260f19089025e415a3c5c8bf10111dfe3bf878b0e21428684b80c0a13f16fc0b6509d8986134c1fa509b8a7e151484cc3b3076200c284bcfbf0d454256176829ea1270b8c1ba50918ed61a8a420c89d1081423e014801b0ada035a846c313034a02c2845c0510ac617142765089807607b405f5087846608d41fa5085807603147df86a0a107227445b50818ace035a215c05309e10f3e1d7845707a20f3c215804f055a04dc018507f875a057c20783d0a0d70ebc835507d85123eea83dc08b20f31f8c47087caa0ef16ec302507587be0f6c1225073910e14ea838c0c120df15f4836c7e110c2224a835c49d085541a613b86028f9f23443e750678fca419647188b291f7091c47d86e50a8a02dc2a680b90b12163c29a811ea0c70c2c15e4425874e1092830c3df07b608ea47dd061048e02ec05c823d048e02dc05c88faa0c302ec05c8223044e3a4a47dc12511f5417e2f6822b038d417609781c6a0b716dc27650598fae02fa82bc1c71f8a1f5a82ac5811132238444450539f92036a434c86910d623b2477c1a70159211e46c884690a723bc42947498e6e1d22828c6290c79413e0148019034605b2422cee11c6a078c76b47c38f8621141de504d8c8a1c42812d0250779412e2a68545209314cc2c45047835602b2813c3a50e36409a822c1ab04f9410e2d78710a04f1cdc1fe9026a05302dc814504182ce17fa7e9c2f307ae3f4c412503f859640ba81bc49f206d0ef61d283bc912b23a444a503d875a1194205872d07a140be2038737205d40ee81682f69053231c4145039817602e411e503781760ebc3b18432a06b219c46bc8d911ad40ce3e288dc87ab0eb41ea5031817623261d788c8a05f0bdc3a3902d9052231c46d502b875a102c1e850298d5a0cea813c7470776409680f88d4a04705f4252823a848316ec0b9423d847a0fac120502184ba1f6447188108f8f1f1c43448c9892610aa457c8c7115d1f263e488c90de9407e474884490971f2442583d6904f219c46c8826915723bc45548c5918e231280ec70907e9406e39883d2a03314e4400c1ab01611f163e28800a02f0ebc39f87630e2140561d683ce87a70eb41e95013834e02c21aec539015d0d6e1ad83e906b940460d1900f841a0a0a806c28f05c11fde45f87f6a01717cc0eb5009875e10b438083f4879b0eb41e65007969a2f7421e8be4a00b0ebc3ae8430a0070ebc2155001841a17142ff4fff842201340684ffd84123fee05b804901a13fe626884c107e93fde05b83310ada012c0694ff58ad6012410b80d09f6b01347da450789c6141a7f9c0b7009a159c0694ff18646034a7dbc3b303023eda078c0b901e13fbe01e8fed81823fae1b88fe98fb2238c41e4fe7817203bc07880af015a061c25084151f6d3ef605b8fbc906f238441747bf8f7e20da7f2c19f02d5208644e88209063238c4184fe3869603727f0c0dd1f833f044184fdf8ae216327ddc03d1f7603027eec05f01193f6e1a383189fb30c440574fd791d2232a436c8e110d93f5636886a09fa723bc4254fd1860602ba7e7c82f11c21f5a7e6c06501b93f2e18580ae9f931f5c7e3c8e10fc53f1647088029f8720147e0c8e30fc93efe45b889d0fbd3ef62b080d29f770a8c7dcc7db103b234440e45938ae203c22c8c5910a7a164a38fc71f0ee93ede3a082d707e93ed62b384ee9f67121c12884b89f631cfc7d7c2dd0ce53eb62e8817f0bc93eae1c58fa981960cfa7d3c30f05fe0fd2159c3f7086e12d2154c2a9056600c23a2c7370e892cb61fb84011659) (ReplayFast.packedGroup 6 0x438c8568e0901fe067c8948301210e104480850e3816a3dbc762822f1e56238c77f88031f3a1f7c84186a30ed63e542b190e2816b3dbc7628803016a42b40608e09007603fc8888efe816b02d47ce87df2106091c35186a10e3a0d1c460884106e60dc4364848907fe1d3425b886990d21dd28c6c57300ee03d27b7cd711ae646347b75193a29a40028c6d18d043e02d43eb8fc72305464609b816ca31b35c46b9918d0fca44c47b7c0c1006600ec01e8eff1f2a3dbc2e285632002415c279918f8bde17c43278710a31b02d48c685f31e5608ac8c1518da31e464405a88030fbe21048c68373094e41128c8c0b5119e38228c7c0c100763bfc8008f94a31b0d1405a518b8182000406e5183868a037a8bcc345063545be18580b0a24f1d8c24f842ca1af08ac82f800901b523361a586c8910f14842834803919a3e743688f8303be083477f803b018a43140fd8f2b10063b1408288e3110e3e6485bc57300ee03ba443c4db110d200e0ef880291a304bc82f48cd83be083477f803b018a1f5c0fd8f2b11a2233476288e3216a15cc7cc908d8bda3fc626d87fa919b23347c181df041a3bfc01d80c50fae3f1c3ef87bf1fcf0d147e9c0dd1f5b002c18c48e98ac6422a473cfc711b30d147e648d1919a3e0c0ef820d1dfe00ec06287df0f7e43143eb81fb1e56234476288d91f3215cc03b88e301ea0d0418c8013110d238e10f88e18bda229a46cc20d1dfe00ec0ef917891a338247e388cf80b23f8a466c3630169232e01a8fd2918f0ebc89348bb80d63f9a454c7431f59229e01d82fc914b010c84648a1816e3fc2336c73b0cd91d1e39b874689ff136c27f44f989b613e227ec4db09f90eee1d283ba877f0e941df44fb89b613ea159c483056507d60fa90b690d70ebc86b485790d6215a416c86b10591bd646c86f48fdf23643f7486191b2229a3e0c8610f8120e6430883890472184411480d90c220323f6c8610fd9213e471884e8f73238c3dc481b91c6206a43ec8a110f9227646388a890f7231c43d489991d2232a099c8e90265221647488e6910723a4452485f913a217a0bdc8d102f51eee46887ba90e3234443847fb91c21fea3dbc8e10f6d220647088ba90ff238444c46f5919a1bd2428c8cf0de914ee441853a909f220429d484d910a14ea3fdc87f0a750f5e42883d68fdf213c1eb47bd909a0f5a0bdc7fb02f504ce3f78132802b1ef400a47b98f7200523e0c7c100291eee3dd80148f6f1edc00a50f783ee03442a081d6a117011c2775081816e4202215c4e10855402e05d900a83b302ec0ec41d5817607520edc0bb03b5077605d81dc8a17138c285450389c6140a076c0b901d903d605c80f4965b100c5964433875e10ca218c3af08611e8639f87a083af02ec0eb45a589ca169206ac0b701a9035e05b80d6819f02dc06744ed89c213b209fc3b3027d0f461d683d09f5f1d047d746738e8219ca284c4e30a11141627185048c6b139c31a44eb89c213aa279c4e109e513c627084f089df1384277429387620a4a079c0b901e503be05c80ee8b2702e42c940d3816e034a068c0b701a117463a185d0a0af13848c14ff589c2422a7dac57121ed22de05b8ff4835313847da40b59f0602d48b78e70816b22dc7cc8f831ae635c405a80b9020a01dc2b980f101de0d4c10f822f210e3cac26785ed20ae0a0c0d481a11c123bfc45fc03505f9226e45f889a85fb079c17e505783be083477f803b05fb04bc82b80c4816b22dc7cc8f831ae635c476280b503be462c8c68eff03ce0bf4795518d822e01c40cf80430a4602b28c5cec51c121f8e01a805901821f5c47087e323130d3c06e51878dce1eca8c2c5f32181460e02985630b86198c279514d8be245323ecc4e30a2a422a186c7d90fc902d640180b523050bf608b8523035602cc13d830d05fa08c411683f4a307460c79585f31f2a43062b190c0a307382402c8035017e1f5c47087e3230308ac06d40b5822e148c05a4803841a3bfc01d81fb1e5604bc05f87d711c2200c82f48b79f0645bc45b8e70a16f02e485b517f8a7a15242ff517d820a02e4117900b04fe008c09d84bf099e03b48bdc35307e9230644e88c0a2f3136c0fd8f2b22ef03143f0c7e110c2221e44385ed0a7545d632386570e2145ce27085b709e50a5e14b8148a2e318dc842516f9ffe3e5245bcf831f3a45ac45b8f94a2db45943ecc8e30fb122de45b81df09ea35cc2b1852d0b6e17fc2ed85ef1f5922de7ca8e09006a3e0c26a84e10ac614b42db86e709d61ed431b876b116d45ae08b91698a7202d28b3c04f0581459603284db0f9a1f94437808b011a036c06e84fb02f2123c1658fd28fb31f64060516380da458a8aec10b22b9458e03783f4a15f02dc088856b215d3f4e851808b080a3f4a8b0c76b0c6e1a9a7ffc563016e04447ff515f8ed6179c2fe515d816e15ac108804101a1455e8ab857ea2b700d48ad47d590c21f528add15722a945662b180b71ffd455e4459131017d4556287857e916f02fc3ef889d116e1a9a05ac1ab062202ce05980170169454e27085630b6e014c276515180be428a7ebc5330bc50b1e1eb86f51fae213215fc2c7003a0afa8a7c23707e945362f78710a29714e4056514986260fd28a3c31b228b1efc4055143877205428a0c18b0bc920164718804a27f104426b513d91ae)) (q (ReplayFast.packedGroup 6 0x4dc88591b521014c7615c9014a46314c491852c78a5a4b1a98dc52d1fe94bae2df92eaa63342f425090eea62f076c94a81d6a62b0c2c16148bb8a4615cc038850711761412989c56b040a0342988c3fd0e8d4c3e1f78358a61b201496f530ba60e156296bd2d720154c2614487b89f2b3e540a553078c0617fc39587590e213e56004808a816b02d47ca5305893a076a981c34f26033f848ce52ff8fca201482f51bf80d614642b991be95ef2bdc97ecb0109ee2c1297dc8850ee54be6086832b01a54bde325865d0e214bd68ce8fc11f994bce36388c10fd54bc601b8059250e1f2c956cfc725594bbe1109110a5db16dc975c51509d9475e26d806504421ee48eb40b5816a4ba602685670b6e14b427652e785b218cc14952e585123f6a8a4c30122914b8e0d7819d07e945ee077917b01e14b8620783d0816b02d47ca52df825e35ca96ec78d0c0545ee250917a9fa3011403581011fa102d682d80b4a5b7080496cc13703b54b5e11c92d58ab2076c3b2842ca5a71f3489888e2a4b3087c07a524b8d9a1a427cec89d07ad38261578030816b492c05a8e089eab0b8c3494eff9ff21ed2738c78d0f55202611185ed101135ce1118d718bda071a05ace71006a02d47aa8d711ae63e547fa85630b6e496477f84eb1f3a07b431b86570c8e02fc8a692d18fbe420c967c6a50ed617f214bc2970f6d490e0f69243250d4b36339868aa29f08e48a75299826e4a6476252cb83b608e4435529983b608e494c52c98fae3f1c95252c78b7e13b2878d0f104b94b1602c928aa587212c41282f6a583106495fc31d257b3f3c06152bb9f82037a95cd28b04ba4ade40987e8a027010c80951918402464295ac045015a02c41818124a5671f5c958cfc725354abe03d83f4a55b088406d52ab825e052a954c13700864a9e2dd81a702d94a96032928aa547019411081e3243f487c06d52a18d7e1a8294fc6670d1d4a769469088a5370d3c06f529990d6181294bc60503b64a5624e886aa527064c531528da51a1f5a948c66110054a3e0ef80c2a51b3f1c945c22701b54a2602c808aa50f064c0455285909e1f92941c65303514a06020810b01a149fe3f2927d9062467293dc56d0662012c06b52798ada044419580d4a4ef1fdc3ee51d58be6475480552758456229a918c5652461478602291e0a4e708ac06f5271855600c2937c16b0e6605b2936c69724d71a5438852698e664052933c12f03ce417a932c6e124c71e3435b519d8512467205ad24b016949868a687110d2e156205ac0b51f29496e2b2925aa0f3233c83c8088a4bf19bc344525d80560b0292dc661225d4906176924122a149662b492591f2902d605a856924b3194c2db84eaa4af1b748b3c655060a1a4a0bad16707a105be0ba801b02dd49568569133214548fe02c8345247e0372929c0770ae6041485b80f106a6421c2679251835a0a0a927c7810e21493611780f4a49714b47ca52498ff61f5a923c5690ca219148a686030bfe1e048215245893621aa91dd23b017d490e89980bea48344cc856523f8fca48f689890aca4771f6c3e7808a91cf239c3eb520580a6481291cc7bf0ff1477e02391dea46f03fc0358531208d48d62b4878d0d613f4e3ef87d70f7e3f1c7e95209807a0a249045233822e011c0d591dea463194c845522f91b21f94916d131018548ae3db9058a453194c8e65227822248961958ff2a4170a2490552238a2e13ba910c0530cc213ca90fcfc9018948763da87b30eae1e8290dc49f0ec61e82826c6512099486636c92178f1a1ed290ac89d10a1484e01a80c50fae3f1c87152118a7a483e2a586b4a41b22bc1eb520b818a3f3c18c5209818a1f7c3df8fdaa40f03bc03983f4a40b15943309172a40703143eb8fc724030d3c7e651ff8f1614ea8fec1ab015547ae8f591fb8d2e1a548fcc5b10b7a1c428fbc6550d1547d636e86550d6947ce2ea8508a3e3011c2df91c4a3df169c0a551ed90da1f2a8f5c5650dba194c35a51e98d7217ec27951e78a1a141a8f2c04902e5478e0258323019d478618580aaa3bf146403880aca3bb001418c51db8ece10ba8ecc181030a00c205ac0b51f29475e3f280daa3ab08c48e9c8c703b547460708fc1063102d605a8e71042215ac7ff804d01ae0cdc8e7c65b239b01342b59172a3970b8c1b851c9804602b28e3c2890631471629784eca387169c27951c180e200c28dfc4ed015a175428251bd90620d1442791bb80260c628dcc5ed025e46de14487c120e546d60b687310572103c80a51b3868a3f848bc51b1835602ca8d7c7fb116146b630986c8a3570c648d4c83920e5469e2b3804d01a1469641a878b20bd468e26a827ea34314e42f2519f822e0c441cf519d869e0c628cdc57300ee0d0407a5199851e00c28cbc05109e5198e32786630e21465646086c69f3314c40594f838cce1e6c3624f2b88320c72762c13703ad238e01a80be9007158c02885c509e502d640180b50fae3f1c7c18ec5045e3cac2f688e31dfe1fec26d8f950fb23e627c1c21f232a45ac8c18f82a32b3824888c05901b502d605a8803a15a3824060803b1dfe44147ca40b5816a3e743688803222146260d5827aa25301648c051119f061f5c7e384d504fe041408b8ec51c12438e02c91889edf016406e40b59ae235cc7b78ec5016a08bc79588e31dfe) (q (ReplayFast.packedGroup 6 0x7bc7394b1787722c5aa2dcf971eba51660f78f06a8af01dc2b98504a8ab2104869545391062352a28c04101a1513e28a84eaa89b04bca22544b8da615faa24c2210389511e0c9825aa88b10740e2544383e602faa20c56309d550fe2b5821101a9307610c816e981b1c643a341658ad6086c06b415982ca05640184b5d957e15e455e46638cc6014c2794b5b96b630345ac843716b930365ad8439087a3032120c3ad0766090260ac12f0076506c0e54b65875a30745b28c1508822d6260bc077110d302ea1d80db192d2d6e5ad8c0b0886305a5b2cc1d087e10f45b2543d99de0ee46a04c1d875e0eb460e8c0b08922d6aa1dcc9f0456325aa16c3af075a50b2a1cc7890f6950de109847a984750dc6118c15086e3072a1bd437182e10fc606543788761114605541982ce5062a1ac20d0b8a01440b9507b80b241ec06e4cdb80b2017c66d51e5875a0ecc8f254338072351aa18c213285f1e44300542d84261334a15c79108f150a60ef8600a84f22242bf50d79f8a3f1c86b5425a262222c2bf54238c8a4532a10c05900ca36a2a0fce1b025e3862a0ec1830061506e3c587dd0189506639983d2a82f1e243978600a7af12141b282cb27ad038603280e098bf183c62f54158e364c42a09c85311c9504629c85e2a81f013c0b5540d8a9e15541f3807d2131502e1b9884126a150260979402a80f04bc0f49402a80b0dcc9a38fcca8074bfc939540199c23f346ca53ffa2c602c29fec7d7018114062e885010bc94fee36a8580a0a7016482953f98da21a8a9fbc041021602b29fac5a70c01181e03284fc8c0318042a08606a7e712841ac53f18ac203f406853ef83c6030a9f6c0ad015e0b4c97152f980824be29f5c5710b154fa610d832701a9425e84b80c4a7cf13241ce53e583f6402a9f1c06509f546fe02391bea7c341b42c053df8fbe1fac060800101b54f7602f84faa5df064c0f0812f02961fc47e392eea7b7005c01185f3040a076c80580d70c06127422e886aa7af0ffc9eb53d98d360ce297cc56d25f11aee38b87448d671acc2a186baa05f021c81753d785ee209c25c53d582ee093c0cb53d38eb21d6c2ac53d184da039c12153cf802e009416253cd89c2158c2ac53cb8eaa109288ec49322394f2603b857301e14f1e24484b6a78b121c25b53c38ab6422a9e0c47120fd4efe396907e885f073c21753bd88061d1c81a84b6a7771b548aa53b98afe4d8406e53b78ade147427584ed0cea005c28353b58db64ece2af8588a73308ac2f69398a76345343c085fca75f00f40605353a6a645529d6c32301ad4eae25287a0a6e7179c9b953a9869e1f947e653a7840a03529d2c04b21614e8e2ff86070bce1dac9d0c7fb11621a8a450c04b11414e7e2f5884ea73b0eec179884990522122982d3051d894e6e445937ea7334a1406d539781824e36898888b271945f60fd917ca71f1b749c753958aa61ad29c9c1fb272317cc2ff538f89aa485a9c6c6cf22a94db62a985fe9acf359c9b653818e8e40d425a4d679ace143405a93810a5a3e4c7bf805f27124a1c77d88b701f63b049c5c62325164d842be5287806e4a1a9c4c7cf111a4dfa9c3c5af0b7249b29bcc6dd009a0cac3299378a70b07f47625383809a196c18284f306460afc0b480d6a70302d46b3850d0a5a39b49bed37d26ff188c2be537d806a4d326b3cd6726d94dee1089278a6f3035c27985fb0d754dae20c93698be6076a6b3d3691ace02d42968f5126d63dfa9bbc1ad03360fd29b9c76b0c054dae9b9888b111241947f885e7042249e4301936b21223e5a9b9d15526d7084493c86cf1f2d4d8e2f385fe9acf359c9b64e33906244c442780c10bce001479581da9ad720c4898884f018603040de80050639359e9b48e331ace14b47364d67816a143401a852d1efe359c9a68f29006a4dac7a881a30afa35ac9b18ec09ad70414117827a9acf359c6b580350282030401a805f0fbe1f5c3ed87bf10da1f3c27d84fd22a24dcc045526b8d761ad43ac926aa6eb196c401537382f20b3420281950ffa1ffc425882908420bcc9b8c28906394dbe32988029c6738cc9b6c52d1c0948ae144922a9c6738cc9b4c52d1f2538ce71980b50a1a14b47a88f7f1df639b49b4936d020a3b049a6857d26c74d8c060536da6d63ca47a8805f01821f6c89887cf1116022c2be818b26c609ec1178ec0a6d73ca40fd8f50a6d3359c6b5805f09b6079c09780bf0fae1f6c7e2886d0f6e1f3c27d82890516022c0bc88cb084217b40e553678f1a180c2a986b0a6cb014c32d84f2a6c7017c3eb8fc710da036c30884fa829f42940a74e33806a00dc71953618fda224a9afc7fb11114d760888ffca3af04bc8eb4823904622e29adc7d5112504ce09987bca6b3017c921c03524854d5e3c685fca6ab0a24151535390e222329a8c8910afd4d3e7df80c0a69b41b4060534b807603029a4c24906e54d1e7e3883aa15306948545341a68246729a2c3451f8e20dc7d68fe2a68719c41fa53418f7e1fac99fc22701bd4cf601180b0a6770f7c1ed8242a6730ae40b75337868e0c6a99ac5bb0bfd46d602691b4a63b1cc498e5333a32a2132998d1ff03954cbe07d88b6a4b30d0492c532d834e452a995c75d22394ca62df8170a64f18b438853258092159c963532380ca036a990c5cf0a094c7e29c80b2a36b) (ReplayFast.packedGroup 6 0x36c3f588410ad6180c2ff872b0b5e0d2c3be87110cde516c7bb864923961a3a8f9d0550be63cca3aecfa30a1e3e8428690551e6607dc6c58d8f03ae0764011813d0ad6180c2ff87890eba1ea4388827d0cde47caa13d4271fc5538e36694279f8e509aa6cc12f25fd4ade0c992b6a0ab11347668059230241547cb86e71f161f9441894c9883a4cdaa2dc7eb10824c363738f8b0d9a4c32a22c34526673f8c977d34706e112c602584b0a56f096c95b9110a0ab086c373844d1d9a01fc3c893331eba088488887eb10824bbc7838049116e415409352ef806e4fd497753338f221134766821b0ad61b9c7c586cd099a50c430185e7045644443f287eb100a21042dd8f07025e073420c9437065a3ddc986c2ed068a0dc28e9c561022603428afc56102263ff282ac6e71f161134766856101ae0d2ca6d4afd80960cb40694815847204dc96a44b1865a035a226c44d15fa087c2b580f91eba03f47d184b100961b9c7c5915f01ae0cb47cb88150c4641540f28f330be608e409b91d2a0ab3d743738f8b1f2e12bc5be84970f52135c30183df0be608fa40acf5d0dce3e2c1968f97095e3c1ca2d819304b620544209054a2bf077c10d8217040a3e5c7838f33095e064c097825b10222014a224afd8ad6113407c8f5d01fa12c402586e71f162bf406b81df0436085c1028f971e0e3ccc257819322be09949868810a2bf188c7d14afd81f23d7407e8fa301960cb48af862315f9457e7cb8f5d03ca5324a2d4afd9eba1b9c7c58f97095e2cfc5be87a90c0617cc57e5055868e536257ec2231e6511362b58afd0a66113257ed3eb089b3e8c3738f8b0962012c069832d1f2e03440ef90b1116e08147ae8f071e66064c2578037083a11344088af98c460992226c12f0122201442d814b039611342d3915e896302dc3738f8b0d9a3ddc2588afd05da15ac57c8fa109c615cc03b93c90a0e14141a086670b96538c33e890126652bf607c90551eb92be67bb80390dce3e2c17684b115f24fac7d14af980be143c554808d0d061f2c33e8afd15f221b457d87170c524f7431e85c71106178c2ed88d5082a1d1ca0c83fd15b941567bb80390dce3e2c17686cd01fa3e8c82a8fa100be143c04687cf111a188c2c154dfa6b6160a82ac0fd1f4601dc27184b10c4615cc28285cb0b8e141c33380b90dce3e2c7bb82ed0d9a538c82a861d043e03d4a6f83411076220436350559f461b3482a54e58efa1c42a71c56b1b16363c2f385ed0ab23ccc3188205260d537e3738f8b0d9a03d41a08370a973017c28794b88f7b0fbc18a44b19eee143425885331f46537c3de8e78a97352e48aa47bd8a1a539476694e30c463d74858856b0422005c3de854922fe180c2ec87a905051ef63738f8b0d9a1ef407854e58dce3e2c01c82ed0d9a52eaa71c0f929c3188c7ae54df9f4600e43668aaba84a0302258c68709623dda3e1c40f079912c628680390dce3e2c17686cd1b1a36243e185871f46160c445888d22621f3c04680591d9a030473c80f909623d723e1c6e71f160bb455547bd86825372258c03905da160c4458891111a206c42087cf06ea5264046808f096212ac005805b00ba064c14f82a30f7a1c943e154dd85da5342a6dc6e71f161b34a6c837105da3ddaa6cc6e71f161b3419691151f2d534e1f5930ea15342a41a094d302063e8c07f8f5d0c4601dc2b986cd0a4a160428388910cce4652854d4d302063e8c07f8f5d0c4603dc73c80770ae61b346c58d8f01ea42a4a6c94db07ea08e479981e329af535c2c054db80ee15cc29286710a0d536603b8573046e061c799850503c614342c194d7911644c440280bf29ab000c6b950a980ee534c0818fa301fe03dc2918f5d0c4639e4854913111161b342c050a9a75e42247bb8f07008a42a2a69c0770ae6362c6c793c9216e128429185050a0e173c16e83f525c60c4c05954d185120dc441e88310631533e44888c10d895306a6080dca99b01c405754cb838a093422554c9a1723ccaa63d35f0af55316020806b015d530e0d380b2a20f005c88354c18fd6230436454bf8d8e230e41c88c2a97b01c428354bb80b215fca5cd35b011952de287915526b64542a5ac06b0b2552ce0208fbc9fd73fac06154b1901652be3df831ca95b083c19380cea95715ac1029450845b04ec11681d6a95310341e654a787920af232fc65f0c9a1c4283dc34f20f54e562a09394a94b0ff41df54a3859a19b6314866ca9431b3c2c0549f8db6157c2c6512f8ab644ba1e5c2c1057e0a441e58710a93b107429d884d0f161efc886549b8ada0ccc06a5499895e0dd2a4bc561022a2282a3ec56f28f947160208567238952560f880c4a9271b542c0949191661a82a47c06b01ee43bc98c93eca91b14b4a45c5b7288152262ae85888d5315a42a986a90c09521e2b7851b0b15521602f84fca907157482454818caa1acaa3fc6750b1951f62b0851f021e162aa3dc11d0b214d5e3c786b28ddf15a49ab45ad8a2e44ba2d4c5ad0dde16a2a3cc56128a14abe03c92aea8ef159c27651578076455a9c8c205272151d60528415036151ce86b87d6a8e315bc2e8546f8b8e062c2ef441f883e0b1aa36c3b916b151ae0f981ed1ead51a60f590d6a8cf013427954659152176aa31c2f3205a1d1aa30c0cb067516562ca85aaa8bf41bc05f545d83da)))) (q (q (ReplayFast.packedGroup 6 0x214642893bf913a19029c8c6371fa94cc6367857ea25f14a432d912ea61b18dc27552ed8be607ec86051db809a476a912c11524494ae6329948ca3b7159429491daa443159428691db8ca613ba8ccc5650a2a194c275513d8ca6510281cc565244140de023851909d940a62b192eca04715ac9c841d383a6476a7dac2ed00b200e45224c0d809a16dca3b4a4d8a4e3fd2524c04901ad29160468a41a61a1f2a519c6e90b2128ae11392b8941b01ac7da93ed2969038609780e088bb117492249ff8ada035a4f5c41d2661275e09b81d49377138c03d9198932f1ccc0b392e092cf057ca59493d8e2e248e203874682d305a44dd4557881230320b4c1691492155c21a89232a3640a2491c93d149a2904a888922927b02ec0b48a490aae10d480289ff0f4a1e8c5068a33148a290421c8483086e275c2018967137627ac46f93bf29ea1f1c49e899704b20dac25c498390ce235c3a445579306155c5068a2b13fe40dc8114983930605a452480b729e226ea4c1c557141a0d8c4c1903790ce235c4ebca4508061d222abc9d709aa155a4ebc16914921e9452687a91482547436089d6a047120c51990232a4212da811c1691492095c4b38473137528ae0b48a492a0626ea4c1c0bb02d2292480289ff0906548425a455782d229243d2903914662934309898282d3291438a81692a4a44f447541698aae1dac2a28a2b204628343d386b1206e27fc05b8435087e11044dd89eb12ce0cec26a8168aa4b28ac5228715206e27fca91c7510ee9408e515903713fe10ec2418a33204624f412c93bd1489408e5198a2b206e27fc241843b017602e452293bd048e09448118982aa43100c5224a2b9456547e3b587aeaa3b02e41ad4a2b949a02ec05c8a330c26183c4c18a2b092e061c122551b8726248aa8cc7df01814c4638d9310a7031c6c9c042f7810e0bdaa8bc43309360e62a8ac49b06ad544e38a8746877b1c841de551181721b044eb837b06b5543e205950d8e5a4052a85c15f043954264298424aa0f1d442125505893610ca988d0352621414e82988e2aa0702ec22e9004aa0320dc18d54ff8e8e53f63ba94fb910a235295dd2bb23393ee67dc82a4a77b1c549de509f8f22180a00cc0190052427a0b4c5550a8a02ec05b821d02d217f2969d2d3011953e62068731056e0f4aa7bc46f0c09113e0f5841d018a113c42e87dca9eb155c2a280b7081a0ac419a833d202a0e34398872d0d6153ce3998169205553c63c6833aa9df1f3c04454b3817602dca59821ca98b1e6435b54b382be15542a2840f04260f449df87330bf9247e490891f0061448e2098275224543de11781f721ee0344011853d01dd4fb625093eca54f043ca5948ef808623ba7f4c3751fd2030a17ec6e505f90386115905f1f8603828e5c043267a4a9a8d6c5bb0bc9403606f934706e50bf67d182fd201942a61b883ff06e50bf63738f8b05fa38448548ecd0696149403886cd23963d748ae8e79298a16048d687d7275e3ddc022830b0162067c9a58f06a35b1b9c7c582fd1c2242a4766834b0d9a3f1c44091ad01bd531617e8e1122ba39e48548ecd2317222c44491311f8e462a8e5c6e71f160bf470890a91d9a0d2c36686230b0222247e3933ea01b3e8c7d0900d1d9a53148e582fd1c22042c7ae80650dce3e2c1a580dd1f8e222436694ed8c461602a75c21b096153a610280d6a98b3e8c3738fa1201a3b348e580651f160d2c06e8fc711121f9489882fd1c221b3473c8125275e15fc7bb850d008a0c2c0d580b10bc61794036948f8b3617428e5c0650dce3e2c1a580dd1f8e22243f588410fca20c489882fd1c221b348e58e79275e15fc7bb850d061602cc0d581a71eba422478351cb8dce3e2c1a586cd23963d74a478373095e3e5c196919d1eed523e17e8e11008215ac06951cb85fa38443738f8b0d9a512c28681ab239602ca806c2fd1c2201ac8068e79008203dc055948f03563d72a47c2fd1c2203dca478f77061614e4a62548f85fa384429c82fd1c22010403580f7015e02ac20a82951b16363c9968f07291e14f4a28862304363e5c1e694e787722b7aa71d4530c79538629c8e10815702b434380aaa01b1b9c7c5900d1116512c28694e30fbe1efca7092e51eed53863738f8b201a222ca25850d0d9a160417e8e1100d6011418580af01fe5382a71c2fd1c2201ac9d78f77008a0c2c06080b10076069c783500d906244c43738f8b0d970304226c0051fb50bf6366844d1cf200d43728fa305fa3e849a6915485f70bec338900c85fb1b947d186e7089a39e47c580350d9a362c6c780c10fbe1f5c89888c11f8e222c467944b0b023b34286857300ee141c28286670ce219bc2e785cb0c463d7484e82fd06821b2c3cd87af0f12539217ec0770ae64f2407a821f045e09b479985e50bda0bf42dd8f06a9b701dc018475d820e4faa226c6e71f16113476680590eba20ec986cfc71fc541560fe8ffa8ebb113476686e50dce1d7403f81271eba41547998f8b261a3ddc025834529b6538a986c44d261a3b32a71c205019d1d7682a8f330dce3e2c2268ecd0d9a07dc3ae91d300963ddca2dc2ed25df233c1a592ee8ebb113476680590dce3e2c7f1875d29c63e8a8f9c439086e05423aec44d1d9a3e8c82a8f3303ee01643738f8b0d9a362c6c7850d0a1e3e848f9875d043e) (q (ReplayFast.packedGroup 6 0x16ec60e50db809e436aaadc56b040a17ccaad86a2acd31d94218461f844617b430f566783ca568e20e95a2accb1124813566383d243eab30c2170bfd59468489650acbf0ee414f565d8daa5262b2dc2e3297159661488634acaf0d1caf3565585c60b0ab29c41d03ca2de2b28c56b042e1812b27c4af2c9b0d1c1b952d983fa4b62131c62304c5592e2578aba982f15cc60b56498ae64fcc16e8886ac8f14e434756458bda5272996c0f7078b01ac99641a5834a0f12236c46d058545be022853922dd590e24b846709ad27ae2f689eaac8314e4b1fc30b21d9452e02080f700d6452ab1ec445204d58ee8a381c4ac7304ec0185637a05a0bd2b1ac3ad07620b0ab19c5d90bf957a62f695e8ac5f03dcb1756318a7243b2b17c0410ad658b6a2880d32c57086c19b50aba1560dc2067c215019d58a6445962790624b92183c30705f20fd20bdc12d00ce06342e4817aac4b0d048e3562388320c7a809c539202507fe0ff81daac4312bca05561f858618dc350561d8a721a3cb0dc6672bb50f161e2940eac2f081c0ed552d8a7254b20e8c18103a14d0e1119616914b149445293430a0d586610f919a983b0f2460e561783ca439286dc0b9040242e409b8173046e08e486d5615ac2a463424b84a50f5d585625184950f5d56e62b995b8ac27420cb0886a0a0bb078482e56118f7e20849aa8367238d583e36a94ecac1b1b3ca7654f786824f229d0c3470d914a5e36893a0a217442c0fe856b0be654fca7b9296ac17003c0a856098b7653ac94b5607a29e42e2aefd5df0efa1e248219022ac0b16ec94b54e98ad653a2b01cf1d1e8647fc7765601840e50baaffc13b03b957f610295fb8be61812afcd4ed2bef569c44455f5895e57ce0f78264a22f064c96f81e1025e445aaf8c1e5083a4cdc8a295a2abdf088c2f6861ca3ff17b48ff92deabdb569c45855eba0ca20f2af4c1e52939579e257841d06e6540441d55e5826e07fca0755e3840a57862f981d8abbf15ac10295cea7e742dc9f993c8abbb2304aedc3470d8d576624b84d6abaf087c8c641d1893a074411f5491a92253b2aeac8811075574eae785ff0f2e4532ae8d5cf0f124532ae7c6030c0216e48a648158be6205296dc5f325b557360f881f31dc9572e05c806b008a4262704c2bb1c11572615f903d0741497600d925cab8f0eb41d882c4ab87567cae181daab8b07741d995c3827a49b2abcc06b2af15706264847eab7f15042a986b6ab7b01d48bd55bb820a01dc85b823322f556e63a0874300ee142aadbc22f03b11aa62b486b30d521ae2adac1eb03e6370a11ac10506aa08d407655b386524d5aad8c7410a1549862b49260ab5f087c31055ad8ad21ac42a985fcaae714f4ab955ab826e4b2c76255a99b9e4b7c6ef55a78bda1feaad2c193250e00240a454818dba5202ad1c5ed04460722ad0c3ad075e11f2acfc3b3075e076a874c78d21d1567643581daaa9f553c0625559840e5562acdc6d90d69566610390e8ab2f04dc0ff804f079205caacac73103464b82ac9c06b01fe433aac8c5410aa61ae2ac7c62327c1205605c90b904022052ac6c8391125562e9f080beab13007c01782bcab0f14f42a586b8ab0b1cc480a5207a10e481aac1c5af0c0956063a1818707e955fe3a0868aaafb132c1ce557b8f1a1acaabcc10101e148ae01e922aa5770d3c95d53db8ad64f6a93ac5ed24e930560f38c14a6cf15a49b351b5a36a519aabbc0652365233636888cc874b00e41d255758e2e1d1aa4ac035292950361f2940ca6f315b49bc53b78ab64eda9c1c56727054f4625093d0a3eb0c948fa55378ada54da87bc0f921ed52b608894aca94b1c6ca5253e98ad64fa2963c051258d4f2e24693caa5d7014497554eb8ad653aaa5ac103296953ce23194f2aa1f1194a875477809a51daa33c56728cd50662079418a7831cb49e055738a961adaab8c329298955be36e9356aadb3f0c0e654c58ad25312ab5c7b70f9602320bac175057d55a63ef87bf2339527e28e949ea6830d3c9a0556786221b7432a95658a721a4a1d3c3a707520c72ab1c6dd2ac3046c89652a984024aa2aafc17d048555662b49558aabb17cc0fd8602aab71dac30255598be61e64301549f8ade527aaabc56f291155562b793b4aaa71e64a9c5551a69a512aaa7d4af0fbd553636886c6aa971b7c2c855498f761f9a996c043265912fe11884bf04fd529e02794a6aa8f1dac35355458b6e176aaa1c6df0d6d00563fb8014aa83159c4505081809a4202a9fc049042e15ac06b50b9840242e291cd2390291546628c908aa7871efca8c50958a564f0a1d2c3a9074a4252a9ec3a9074a00f414f553b8a1e52129f5c55d27d554e62f982070c0954de19980d2941b040c50655358b621742a99c55d290d433e02190ceaa630d2c7f7552f8ce61a32a96d2e30161472e0d391caa08f01ac07f9046aa5708d48a44fd9808e14c47ec552981fe01ac8f05527866e3fca7f3c8891f8e222c4188fe6a8f3043ca3c552583ae15240775521903a20caa8ec5330eb93f267e49128aa3744cc047551182ae00c286dc9bb21b54e162f488e58f9223943ba50d589ca4352567c347159d4c3e987823ea5af006c00f92d6a52f15ac10b81370be64a5c9c252df83c24b7aa81c3310d7153d60c992ab83c24aaaa59d49122a94fb601c82ed2971) (ReplayFast.packedGroup 6 0x97e18886dd2f6a04040358fd92f565f2c29c80b303164b8c1a980ed07360e7c10f8329094e559431b97c704be5f2406087dd1026098abe3d7cb1cee3dd478297c701695f2e4088e35007e396a408c03d00763baa12fce351cb639447368623051207bc1dc825f054a206c40857c99dc23cfc7a897c785123ee2be2c4db23fd3ee60f983b91f720312be1c8b32e31033e19380ce9a07340c68083f4ac630c44b1857c18c6e4842650cca1193e0fd2bdfc12f03d227aabdec0452ecd5eee29c8690af731fdc40f57b786224c7abdac06b02020d540768497073d5ece29a93eaaf5714dcbd557b18e86177aabec3290dc255f2bd7c5bb0ddd5eb697182e301655eae0808a32af53003c15257a78f225662bd2cb5d15855e8e14d9026a03b1c0480e576b86225daaadad76522712d7e5b08b350c222d7a6ecc5b5027205b26e4d5b51bb2079c6e457a184161e64b7256f5adea3cb40f88f18a8d701649434ee7a8d63b9c0f88f00af3f16bc2d252e1a5c20af2213c231084e5ba260ec1a318394cd62ae85f326695e761ea8ab6ab930c94ae4579b84b20522609c3b91825020614f800901020522bccc6dd2af5572636e83050caa5724a4057978dd25582bcac4d524395d562b79754af27157cbc8c56f20915e3e29985e4af1b0e641ed8360ad0b068cb42578b89aa1ed2bc4c3290d661e549355787ab6610b443586970d615e163338690af071e343d857818aa61812bbfc0c12efb44c444587d710da3f1c9f1d3e30af95dee29985bb291345fca4450e98ad243a2bbcc5250a095dde3c69480a0ef56fc83b46b98f3215a435c57758dba132cbb9c78f0f695dc61a082e307314f8e9f1861126455dbebb2806f2271530e29c94c2aedb3f0418d576b867a0e6a743c1ed03e23a1abb4c07120255736ae680b4ada70eccb6943c582020f121d0c32107413f4629c8fd0aecf0eb41d882bc8743132c1d057658e821a42b3ec4cb2cf95d8e7e686bf0c0d5d8637495578a3a555ab7fc5332dfd5d7e0849758aebb5424412575b8bce180ababd57f2ead5d662999700a52b42e496d92952bf55d5e16196a3875a5a8abaac51d0b115d4e96d975188324dc2ba7c7bf1f5a490aba6c6e70d1551be9ee946f01155d2e7fc87b2ae933fe490e574783d65d02ba2c6e70d255d0e0f695a4ae831074b9fc31d001e0712b9ec4cb07315cee0be81b0a33f1354373919eae7308bc0ee573790da4f72b9ac6e724395cce38487a087430c1437383a0ae6317b40f5949ca8c7101ca31572f91822244998572d83e651b2970c73125c15cae03885088f2f1e143cb914d0e2216bc2e5917f0b4a008c2825729825e1edab93c21f03894d7e9af9330acd70f24b355679834608342dd9678acd759aca53559d80365672b92c6e922014a26856913325115c4e2649712a363045c18191b0ae471cfc3d9435180b21f5c3ed8fc70f9e036c06e835101155c86375947a937726ec1fa571f8f6a5c763b5971b8d9e1a8ab8cc6cf0d415c5e3d987b52e2b1d5c25187a09fa73f4c06054cd8a4a5332807c19f201d5c4e19083a0ae23123c3948692ae1f196439682beae1b4eac13e448f8d261a44316866486a305dc247835111955c2e20e81eb2a024162b84c12f13d55c1e3739705823a44022c7c5470a7e163a821c5b920855c0e03b8504ae031b942c856ff8dca1a4ab7ec4a704c957961e495e4a53308042f99298a1eb157487a55fb840257eab7dc1e7017d45de0f39176aa370bb4a8d93ae829f003c142814eadf31074a8056f784321802b7ac1eb03c63d5ab79c219285d5bc629c8fcaaddf069c8b7416f8b7605bab76c6c52dd71e6c3d756e983f65782b73c521235b068c8d6564982525922b72c5bb0c015b8e1068600858f122c16356e1868e5b7e30a86c8adbb068c106860104fa543c0b756db83f617ccadb4135826a1742b43c1a30b765a1a60ac5ed18295b6635286370d115b5e2f487faa69f4d3c7ea541b83c6506cb6156d589ce0a4401856d3875a05c2b68c60d0ff55b3e2f587faad9b4ebcb65c7df2d931efc97256c78ba2176ab62c5f303b95b0e0f18d72ad83199cb5fc6cf01821f7c3eb913111821fec44586c52d7b182c2c056bb8e521992b5cc57300ee141c33395ddabba0302b5bc3c1082d5ad60d38c1cad67563c06056b1834e46b2aeed5dd0fbd5abe33386c6ad5b10ec1b956ab84261802b54c57f20da4ebab53d09d0f6a1ecc3ab87a12756128c8c656a5899a59f2b51c40b07e95a862668280ad3f0304898888b26615a7636a8aaaad37171c2ed5699a262222ca254fcb808a3f2a9cdd13127355a5e31b8692ad2b01dc2b985072d274f2416e93f2aa4b011482350f7aa4a43dab48c7bf0bda2132104c1a3041205aa94fc2e3253d549600b801b01f208bc0fb9524ac9301dcb2493c8ad1f0ac40b7568d8bda0d1c8d5c28923555a2e42788bcad1322c4ad396831c895a1e106816c910f15cc44356858a421792b41c22f27c9547e832951f0d455a062f69296acff265c1e8872d0c0159f63c887b4acf71c1c3d056798c0254340b751e181fe01ac0d591e0acef12541ac50d983ca064c1dc90d8a14b0a1485251a9a3520c72b36c2232cd959c60f29670aceb1b44b265673ac4e1f32b38d34310222014ad150f3844643cc96f566f83de052ab36c1e504b559ae015940e983b))) (q (ReplayFast.packedGroup 6 0x42243eb886d2e1e196c6c384f50dce1a4489c866707de0f7427f81b10b8e178abc3c50d24ad5c3e28695c9860a5d12ae2c297060a113cae297fd1e0957169ac9395889e3d6cc008296a26700d40459133269547ae37095ac889f113c14b91eb02025ffc6d351eba3d6113c14b850f2eee5ffc73c97df1c6947ae2278297300239428b8c6cf2e321a8c3a7871d10a1113e14b97e3089e04048b898011b9545c60809777211244c444581ed060a47ac28697ff1c221b3c37391710d2547ae99898011c21113e2879359006a113cc00969f1e0d113e18283252b92195436e9481057e55fc1d6903d07320d5407391eb0caa0c1419282bf076a5204b87876b0dba4e54abf85692b665e1c8fa8efb2b8a113c76b57e3852e0404bf18de92fff0c14bfec6e72ffd5f8e14b97fd300200d4bf158018cb65232bffc65b0a5a1a4abfec2972eef0c94bbb57fb80be5fdabfcc6e72cf95fde9c49286ab5b1e342b495ad270e1ac28f5d1eb15f15fd606087d722624314436888b27ba15f43049072afe714b434657f18ca61a4abf7c5b70ddd5fb635f91c6afd704bc9154297852e5fa629681010b6e1b9cbf3c5e50bb605fc0d883db08264872bf2c6e70f695e263ef90832adf5c64960c637291944f62b286530dba2be42d8978895f314b489e43178652194cab7429782020a5c6f98f751dd63cfcbf08e5a852f5f2c14b831700be55f428792c11c6a39440c9808b0fa21b74409878d0f6a129c2658e6d03de2be2960d7cb0a1e030455587df0fae0a243df886d25820c62beec3290f3255bcab895bf0ca249b42d786eeaafb361c0984317852e04047078de91b96369c844913111164dfc0808da72f9604046f48dcb21121b7428687df10be07b4abe878d0f6a129c1ca84cb071e0e0c26886931c0a0f3431b83b90896300c18b8fb8aafb040436e850d1bd242243ef87bf238e0d04bee957d1c095f7684487df051220841dc8fb9053e18dc7aa4297af960404bee82971eb63944bf1d3971eb90a5e08097cb2fba0a5c7d18f071cf25f862879358852f5f2c14b97df1e0a5a7c71a57df80be4d6473b86cf250e4d6c2bf42978a1e0a5abeece111c1e37a46e58da70d9e42240f68aab0fbe425c842850d11821dac31b86e71f071eac7c18688af0304bc20e87bb10664dc2a65c7bf2c2d21760ef93e9040a02d46ef83b9025e10749b88833106a1fd43c5885d29965daab94c79904320ca42b486dd2ade55c4adf95730c8a19442a886050b6a498200ac0152ed504c609884db02023e8c7ad8e0f00be5ca407d856d06560354069828900925e0478257ab956e1f0c534578180724fa410280b51e6243640978014ae5304c47d197291cee3d6c36e85690b765e042b481012fba383ab94c1311f4604047078f5b1cee017c26d8f0503da1b7401c8d830ad25eac05a95b32ae21e64328926d0b5e0a24a9c80c51e625ca43eb5781843255c43cc9780afbb02d4bee8fcf29295f7605a929526e25f2620e8f3094c72a043e18a62af5707b40c98039292a0ee43ed87f521b2054c79885a72d2f17cc3775617883a4dc2960c6bf290904c609892c12ebe3dd2960d75f265e04047078e77007203043eb87df0f7e136c96052d780be1b9c2ed85e50b8e062c27f80892597199c1718690a583569cba98f30863f003c18f441f8ad602e498985f3040a4b5a098c1312ebe3d6a098d75f02610b9e29993ea8263136c0808f751e0a383c02f829701f604047078193007e36146c0856b27d202d40f783b9025a5dac86c815302563cc42d385f3040a1814965900a825b0ee4144803f0ff21fc441087bf0f6e0a9414f91c7063a04c409686390c760b9c177834d083d0a5e78281011c1e064c02f8f75007e136c73b81ed2486422428687d70fb61fec3e787f50bce022417182970256003c0978f312d2e4b04b0b56979e0a00fc05a8fb92c631b9cb4b5579880e0bca925c72d07a948de93686b89fa304dc71941019fa204020d7c047246d0406080806b1fb245ac0d78d35249658c465a524b835e5eac6c38d4b007a0c449a686230e8215f4a76850d24954bf641186a096df0ee420e8b6e835f01ac08080b9035e5f5c6a392fd1af6138c9e49099068200cc02097c919614bf605c806b2fae040497e80432132151cabc97dd116e32c2beec3411a8e00f4be457d789c2011c84c52fd875a01ac08080b91a8e33d4bd58d8325fa32c497c80411b16426484d86cf0a8e034c877832706fa35a41dc89f0a5fb360c1f2870d09ea19cc26d81012fae4bf468b57db845e03bcbecc54903b94bf61d792fd2db634c2bebc03f22ed4bf61f384f50e1e174431190892262222c97e857cafab07ac1e257d383c65f46a0d80bf00221f821e2c03d018906be1e281aeaf9f1b84bc157cd8c7618e447244778f3211dabe4d3c3238d52fea5f91c6a4cb152c29e9264af8f563c84457b5935e0a6c4de41afac6206babb5c03f03de097e1dc8148835f45ac0358101062214e405980af0036097c373806b020206bc0ce917b0a925ed4971835301da0e6c1cf823f08ce11540ed425f84be1b9c08083110a7202cc34d97b525c60d4cbb5425fa2d6097ab7ec5ed03d2107414494b121f5097e080806b1fb20c44bd5825f1e0e3e8c7ae8e7905fa07b4bda90890fba204c29c80b303164b8c1a9839f0c465bf2131c3b90549) (q (ReplayFast.packedGroup 6 0x81c14993f51f290a4eadc80770ae61434283866f09c602e484c97030b961dfc0f681930ce200d410382930062180409591ee962b00d427180b900ee15cc05a95cd017e1f6c3e787f51e0a3dd40c983b92ed65d0c095850d00624b9c28343f9874e0fe400a92bf1cf5106e290942287f300547cf841b006a03043ed87f50f9e1f5c7e28435052a0d8c782819303da2c5492195a5011e3e5402e872707f24e7258acf050326360c03b857306421434283866f162a081ca97d2df1e612c562b9850d2e0656e458a85d50f2e1802a37c50d2c61106e080841b1c1d508e03b85730a0e19bc33894232e0550962e5967e878f0f1c32c82bea57f1484a12441b802a106c7cf850d016a5094a4a87df0dce4afa8a7d14f07ea0d5407a52bfa1061434ae486370d4a1dac03b85730a0e19bc33897032b72173c2e592bf0f565854b99542580ee15cc283866f0ce25c0cadc8cbb2847173c2e592bf860a1b9c7fc97450cb21ecc90e879f0e21106e00a8f9f016a39dc78280352b9a525420d819324861f6c3ee8341001600243fa8813231a4afc0a4932f843e10dc12d441ba92a1f7cba78f04802b005499781010266106c00a931b1bd14b5eb8d90831122455220dd2d7083604cc28784db1ca200d4bfa5395806a5a7a20dcf5b0267005499781328323200c31b971882674b5c20d8133002a04040c886dd190a320494cd5ad2f5e47d63289422832306440808e108323040436781911b4e37cc83bc03d2d6506460c881011c0a0c1408090770a1a369c0f880c30fbe420c8b8d6312e3141de0808da70d9e07c4465d4250185106e09983a78202383a099c133265e00521a6c6cf296504ce96b8015069a232c09983290dba15a410c879920ed04ce1a68015119645c400a81010ad200d4287814106c6106c55580c10fbe1f5c3df886d074e54ec09986bf238e3db220dc6dd09ea0d8c14a804f064a0c1432a91f508364e528b8c0b9196a32c4b9485692eee396c73680390a1e017c2dd92991c8610749b888330f9e21c4a3748cb919600d4287814106c65a7c6c481330b765bcc7cb48cb9cf2143c998888910da4f7444584db109e165ca9d86690cce41943678caf19661a848b886370072596cba645998a9218121a6c0151196064498d957c832308641e48321009e16ec18281730056529a099d4950fb61f3c3eb886d0fbe1efc01a805f09b6106c9ee84fd22a2022c14491c726e21cf433582ef03221edc1a6841d0b3204ca465c8cb2afa4b5e98d80149197005414a80b506c6232c01a841b292a14343eb87db10da1f3c2dd92d691974dd473b441b80be00d4a4a87df0fae1f6c3df886d0f9e0e9ca42808b0e7619ac0c888cb069a106c18d40cf81f6012406753958582359c34a828f2a5d3cf618297669a431b7432a95ac852f16ecbd785ef28c90056080829701f6348400a8f3d1bde0cacbcf48c78ad60814bef93129047006c46340159a424e5400a829701f6040479e8de30512208c193979f9fe637a2411cde31b8a00fc6f383b9104618dc8e68de89e7b34849ca82971e7a4ba47704f3d9e7a00e402f80fb09b65efc7f9856b27d20354102979eaf7f3cf407d97be90475c6441182a4af7f15ac193803900be136cbdf91a701a25e7cbefc01b2fbd5efe193803900be136c10292e92f3f3d4467f8f129e7b3b7407d97bf0ad64fa406a979f1e795efe1938f3d01f6136c2b5979f01a2006cbef97bf1e1d5f7e2f988c783b6402c24e88c6af3f136c0ef82052e123c3ab01c69708654dce46a8744a6b718dc8e6514380be45549ad92869a43005414b80fb02024fa4690850f26e6143c2b59603234e03446428c812286006c2f9900b03b608e421687052bbd580e10292e92287136c8ff8dda9a430a5c0808d2122864dce9748dcaa287348414b856b01f604048a19373234e03541958e10a6e7040410297c526e5568e9748e10a6e7376c9bc8de0a2870a5c2b5801509b6450c998888b20ca213c9b9971aa2870a5c00a93951a421b3c07d93e90ad613d4080836303be0814998888b20ca024441895a3007e580c097979f0d4218dc0d494671ace169c8a1579fac2e3812b01d2e91bb5568e9748df29a430a5c2b59395002a03ec69096032b464c4c2f98205003603540ed832b08323bbc9b8958d26fd568e14b8015272a3484b0180fb27d24dfc44588312f3e4de4ad1579f9e023b6cb0b8eeeac0703ec2b586cf2662222c444906510da54ec333960301a200ccb8c94b92f0318dc171974cac074cc4445883120ca03ec9f482052ade568e7758ed72c2e3bea690d7fb002904c602f850f2fed005600a9395052e03ec26d81011dca37b47a18d3b00be00dc098804d1fe60c9c05a8cff26263c5a67fc2892f0121762868c0c802b0a5c07d801519fe4e5477681311fe60c9c05a91a703be081476c841d26e220d43c595a2802b4e5414b80fb02024fa4abe91a726f2005442e8df6802b081405a84db00be00dc0c98d211efa3ce4144812f0029348605a84db2c060ee40c9803700be07bc26d8289002a0eac0978d21025a054c2d3970f8a5a51daabed57d1ee94e5614b80fb089f15ac4504297889e4e5414b98011ced59fe09e979eab8b103cb3f5395852e113c08093952ffe383a9cac297060a113cae2850d272a3c1432d9744a72b0a5c22795c5272a143402f83050202) (ReplayFast.packedGroup 6 0x1c34387870307ce0a4a7cac1df03ce30646824d539f7e1a92695c051075a0ecc01a85bf02e231660b98c538316077c91d4c519902143c6bd4c4b8f325682624c3ad07664ca2608c3af075a31c463b8c7d111f0ee420e8ad888370ee46b443c3856615dc1f183e7111e08fc1e180fb216e22dc20d82230266347220dd0b7189204041ec83e7036229940c98c1087870f8c1f3823f0c46040405c857707620ecc20d83c31892312c2718077006600c21e1c577189a0f0c0998cb6878715dc38483e3216e0f0c8c683830f42016cbc18cbe989b00d4be9441b8202327c6388c4d19ca064c0f68c1f0a1a143c68e8d170ae601dc28385b715f2199c20d8d24989b02e42bb83b1076604cc68e84e300ee00c40288d1698975f4c6344c49820204cc6444c11826633e2447c2b302020f941f183d907ce0ebc1d992db0be630640d881dd03be0814103821f111e14346088c4918de238c3ef8cf5210616dca208af90c6e5c646814c4983be188c01d80bf0fba204c12e82610326129c63e8c4d0bf61792608c577196216dc57c805b197d223e3118c11183e31a40c9825d1026223c9bf4c1f8076517a608cc6f193641bc4714b8187620ecc27191c096f7081460c40a18b7602825bcc21723c92bce03597d694df2e0421f8b7893d3081c60c40a18086069cb694097812e028484c42b39a5627a453782b30c462bca585c7212a452bce1f183d909ae32a46958af308ce2afa579ca8b03c6306468642b39a5627a45bd8af31aa60ebc1d6862315ce2b7c58587510e4221a41594b0b8f222c2a579cd53075e0eb45728adb0f222bd43a887210eea23ac46b941515e52dee53789e9075e0eb421a8b7b15ca2b6c21f8abb29e22bd25bdcd2b13d2188c1d783ad15ce10dc56f4a6f93d222dc4f483e307b22dec26b8d531a5633bc0f78c1111f60ec41f383af075a0ecc1028c1f15b22b9c5728913287a094412c804b152e29bc018823b00d606c260fc9e907c60f645bd84d71aa634ac67781ef1822081420e8d0c98230ebc1d68a83150210dc5424b7b93d234ac1ec83e7043622dc2b58c1919de51446868c790362078494949e993d234ac3118b7b043630646868c1103c233bc2dd91e4983317ccacf4c119a560f8c1f38d0d047e088c59f4b7d84361e6419995a096f715dc5bd49e99a56188c4f44b7b825227f682d8d5693d3354c1f183d909ae15dc1d783ad1f2a27a46258c51141610f45be8c53183d27a61d783ad13d231244fe844316f6314c60c49e9875a10dc21c8c1116e627a4629c0cb067e0494ae58128989b0ebc1d68c5921b6314c21b8c4ca1b70ebc1d6843b088a312262cc3af075a312c628843f18b13e566a983e307b2135c1d783ad1f2a312c628843f0f1a31627cac3af075a3e5462484450f1a314a7cac3ad086e10ec3c68c4c88e30ca41828655290211c415f4b158ad249ac3c986b2874f194493042efa75e06467df971880b70e9c177805b002a064473a86cf29da222444590650b8a200c2b186370d3e1dacafd8e45285235ca0c8c6cf29da222c832819102023e5470643a780b60bbc1d386232942222c8328190910f110418e43a780b60bbc1d38886801b00343fd4887ac1a224446080770ae656e436788870a42199c33897030d8a173c3cd8cb116290e9e7ca960d00ee222c89893af111256e42718101017216ec060800700661fec84c8df30bda436c6ed42ef802a0bbc02d931b1f3d0bbe02d82ef26360e9a177c05b0fb20bba407c80f04b935ce7e295a7002235ca0ffc137085207fa177c2ef1ced1cd61bd918c8787453c85b42ef80b61f6402d803523de0bbc0f881e3016a3cc406090a10fbe1dac84186a10c6e17cca1292db08520ebc2dd80772b72221c338866f2c0e1c441e1873485df47bc01a80bf257e14842dd914105dd4afe2dd92bea3df00d48f780c085df15cc29097030b9e01dc44386e705dd4afe10086010ed6425a8f7c5bb0a42450436680770ae65c0c28385cf23de0bbe33887dd102616ecadc96f305de02d42538ff92cda347a8f7c5bb0d36080430095b90b764b6c1d790db217208e42b997030b9e3e9cb88514f870e46327cac0351f07188c9a694a088371b3ca5088911126205c460825d2c321b1a1fcc0532051016ebf4805a86ab3e9c89c42efa43a1ecc1aa84a523190b1e8a78ff907b64872149c4e10ac652342db86570a0206c41ec914d0e224f4c2fe405b85261b3c080805b1b4e5f1c6e5408f8d9e5f1a02dc2930d9e005402d8f031cea42240f687df2262420c460888b0afe143437390850d4618dc3b58f8280b7016c71a80352d3e01dc01a8cf50ae656e428697030a0e173c33897d31dae453c02ec3db09a25cd202dc6cf0326106c7ca857f11162224446906510621f3c943808f0016003402e805b109e0fe472d82ef0d9e0b1a8c3c29b2e310b1e6578cb32d9e17a435086a3063a0c6438e8639058d0fe665883f89f2b32c403b85732b721434b8185070cce19c42e794ed299e1e6c58ac6e72e95106e0c980770ae61b3c84481ed0fbe1f7489888c11026222c2bf850d0a0e199c36386c506821e6c8c6821f04b6129c8c343f9ab72106a149c0151f3e04047078e7702020fe402a8b151e0a42243eb87db1f8a1f3c3fa8f0503da064c01a84e3017201dc84c85732b72221c290866f2e06172c96f877f1e62))))) (q (q (q (ReplayFast.packedGroup 6 0xf8c17682410666135c0728d111a0a12bc5374241812e15dc9748ae506c6049c58f80cb0192351c1769433075a0ecc6c58b130daa47940b594b90baa35ec2ec945681cb025c2bb92e915ca0d8c0938b1f019602dc0648d4705da50cc1ec83e5062a0f8c1d883b309ae456c120894d006201dc0728b47169a35bc1b494b8848334b40f0824119e5456e1d783ad083a29bc5a5911388862f6a79ec3af07660754acf80e30a9e426258fc09706c615dc09380b707620ecc58f8f3d222600c40728097068e1b6404b86d3181145461a38096a2270f641f2809706c62b9418a92e91902262c17681651a520d8c1f183d909ae350c25789b49e7b0124063809725d22b94589c3e707b206c41f28363062a34c46a38c8119ea0bb40c98b1316f6078468b4b1f87b20f9404b836315ca0c5497480b707620f9c1d98d311b16351c64086d505da00e44c594b91af601dc0188049036233d40c98b1e95cb4ba405b809706c615dc1d883ad009653ac889909915ca049c0719151058a1954a9f8f3ca2a30d8c1f183d909ae0ebc1d980cb03aa34c46b48d17095e594a572c09706c60f8c1ec94eb09ae4ba41d78d311ad212bc5728b7b2283107468b5113812e53ac97484e30a8e009c6289113066245048a88cd71af6362c6408fe72775454604b80f11a62362c6b483410daa58828a0c54f06c60f8c1ec84d70196567c6988d171ad207942578958a2274ba405b804b07620ecc01884e318a2025c1d682c5057a1a0c32a8685143e1b546c54f3d812e01dc6288d311af6362c6408cf50daa450a59bcb3701962a52644c203247531667e091c69887143c8a14c3f8daa52e25cfc4db109d2de6287928696770d146024af5875e0eb456dcadb15ca10fc57a4b3999120bb46a64a93a68e4452537c3af075a2f1480380cb154d25de553829b15b50ace1d783ad159a301461f8c431876032c357843d14dd0a4e02683312281025e159829318b22a4c04b897720b6335a4a1c0b712852a5e05b84e1009a42624bbc09719c225dc64b8a9710ba335a54bcc6b016e0f941d883e707664dfc44687cf19ae1384026803100ae01f49438517198616fca3b497798d600d406087df210655bc66b409792ee4a2404b4977812e25dc4bc8c7100b24a34856497987c60f9c121894692ef47044a3905b1a2d251e1d783b32d89206619183c28f970a24131c03f04c5025e4a3809716f615ac8a78ce512ee1f2c40c897918e204349f488a11a223424144803f07720a9431b90dd1a2d25e65bd8059250e14346068d1692ef2dec7e38227016e4c8c8888d1d128631c24a3c09707c60f9c1d783b322ce327a4a1c0411701025e1f183e7036608ec4a18096928b0c8c0258f3c928708844a1821b064e54fc8408b3503c233d24a1c56b016e08841d78943021a010445b8a9711422e0420e8d431ade33cc144803f23ad250e4a1841d18fa251c4a2821719e64bc42868c0d1ad1251663e8059044225149cc4947883a07846798b790b8a35a24a1c221075e25e454b894318fa01649cc494383ca2ce40658b9e812f0f8c1f381b3047608842bb83af012e32b4949841d02422a5a47ec8892941025e1f183e7036608ec1108577075e025c4a1812118d223f454b9111037a4a124a1c1e10142326a04bc97707c60f9c0d9823b044215dc4a18a79128e048404b8b3b166a0e4c5a08579167d25de1f183e7036608ec10c8c9b12ee088419092bb194d25de110897723fd2a4e62c829305660f8c1f383af075a444c8a881b30476456c64b822115264a0c949c1b3075e32b420e81e51672028410e4a93a2b6325c11083e307ce06cc11d8577075e048454b841d195a0ca4549515ba512456c6268c6aa2b7078c8ad8ccd007a02fc3ee878b01424b7c661528983c651cc06152838652132c23b526b864a450291ec227192d48ee1f183e7075e0ecc8f7c24303a947061f183e704854546159829318b2444c1f183e7075e0ecc8a891678be6090c0ee5151a2a20f941f183d907ce328466290890fbe1f5c3df8fc721c646746388d0922b70c941e1515187ca0f8c1ec83e7075e454496d8ca1198a459c68b80510b8a40e4b698d09031600f4944915aa2cf0ebc96d850d1fea345a8adc0a118e145461d783b31936330c6728c190be6077c0ee821f2566030a8a0c3b1075a198416251138526316415992f9222614348a0928319014506889850d2506143497c832b07b20f9c1d686dd16fa54fc8b38d6919ea06c46a383b903262c82889d2f90656444c66b8c8100b2089c88887e70f9e54fc9438cf4a2274be41f283e7009a02dc2709113213131661498c59228234c28a7c049042e09028a0c4e1016e013484c83e507ce416c889c07d21b701348144c599a62416c62c506f87620eb48894c59856634c41d883ad18b234a4029865b060a0b0a62ccca318ea0a4c664956921590f0e18197bc85270acc1e182931a6113a6a9d923d10dd0a4e974810118ea0eb41d98ca3006a0a4c00b805700ee34dc28784e919d216fc62c96d289d3143c7ca915711c61b343eb87db10da1f3c29684fd2596428a149cca309c2040463a80b907b20ec41f383b3006201440d88ce91f2a238c3eb87db10da1f3c1498d370a1e456ca9d93dd22a21b3433385c705c614b4bf984e90bb90a4e08084e101720ec41d9803100a215cc28a94570a0e) (ReplayFast.packedGroup 6 0x2bd48e78cbe86fb025c270808307620ecc1be80b902020414018805700ee2af46498d9515e63544aa08afb997e2bd601a8aee95e7025c27083b1076602e40188077157a36540808c9300ae020c08283e507c60f641f3803915de32fca5690f70ace35d46928ffd0842340a577c50f01822b963eb87db10da1f3c27d808b0a5a2b562e3818b0bc52af62b28aad8ca645ca1bec09719c20df49358ccc86fb020c9138c9709c20ec41d9837d19aa2ab4018923114cd2ab601e80c10fbe1efc05d96171989299e2b283e507ce01f4475c65324450df604180c9875e0eb41be409781060ebc1d68033009a014c04b80c911d6325c67080c10fbe1efc5338aad06fb0ca41be4aad868e3342533d1c71999276e264847491d723ac1a7890180663f4a475c053008e01346348ca7111f016498140c9809a032495c8cbe8193032404b805100a6223c6668ced1a8607cc909488f812e223c95c8ce08103002c040488f806655a406040c9812e014c023804d006631a463b80c10fbe1efc8ce8c6a812f011c04b8c93008e014c63b804d18d2020c00b803300a231bc06496cd18f11fbe0fc81d48483084c23e40c9820a0edc6388c1122ee0ca4482409780a2013404b8c9b1a021fbc064850d0a1e090467c47ef809a014464d803300a633b406087df0f7e0a247ed8cee812f4ae404b447787722f02210c3af075a223a1dbc3af07665f6a1bec4c908ed0906041810527921b74329869306ee5e92064c083020a03249e48515157a0ddc1be97f081931c241f187a100661c341f286730191027632997f2812f013401980830e1a1c241f283e3197e02746b281050f42025c6ca86730a1e0326555852d15f61af457f4097820a025c85b409d809a32fc0298d51275e0bb43ef91311082222c369808322aa0dc46ca8341231a025e10f822f11c23492041c57707ca0f8c1ec83e7012e0d8c0648083013a02e41db8d3d1b16138417281291926090484c805300a2354418a8d0303620bb40c98a668483020c1db809d1b160b946498d3d0482015c03b8d950a1e4d646958d00876f025c04e83b1075a1b541db842105ca351c02287ef0fbe420c185961e8fdf027421083b705ca351cae5854f1a62090406193ef03be567c68b442184820eb41d98421111644c4061934b215a03040ef8c6f190200cc2df81728843025c36a857f0192025c1b185770252090436a809d0172143421084e300ee4f242b9850721320d043338033018246543ef44218a1a025c36a87ef11d60edc04b93bb22a631da1dbc0970daa09049d79131111610841db93bb29da31d21dbc3b7013a032404b83630aee108409493c904824ebc898888b0daa23aea768d368fdf31442bf4421812e09049d7913111161b5404e82e529da34c21dbc241275e1f7c3df96248483025c1b183e507c60d6404e80c919620904172c0b915e509060648083197e025c36a83630aee02746588ca3025231a49e48cb7069a143c31b91431006326a04ec0c9012e02741208345192d09061208cc905ca222c89880c327de077c91d8cc485cb025c041824119c21b54a768cc88483025c1a2809d8aee025c1b18083019204941f283e306ae0eb45648ab5067610d419c8295204e2b52041c2e5013a090404180c3275e077c0f189e918960cbc68442e585ca563c04142e584821e3c366870907c606363d087aa8147028c04c8030813b025c3698aad048203246328901086a020c34d809706c615dc1d183af075a1e3c36c89e9193e45445b689db187a27745698c41188e302410c8721025204942108779065e326c03588eb194e0edc84c809f013a2f5459582e5031a1fba556c3e307ce03244808083012e077c60c8c9f047e188c1118347175d24061f2809706c60f8c1ac42b39f621a4214cc5650ca61ac20a1c3ad18a2050c6a34083810634c20a1c32f0caa44da041c0c91946025c1b1857707ca0f641f383ad0aca4b1c674803b26961f5c32992310a5a04a463a81b124b634a418a82ed15522ab4551890114ce0a640a180830f6d090604b836307c60f6426b921881cb1b643da40c9a5d234c41598b7d0566025c1b183e325d20324072824107b2135c1b183e507c60d5c6a38d6919ae0cc42578b3a8567025c1b192e9019203941208d470566362c6b48cd70daa29be257834512ef089c80642b380820ec41d6832d20c5090602080b707b20ebc1d6806b01ee426c84c945101a6151c4898911217a590c48b84371a8e2bf46b440e581924ba404b80e512860d8c1f283e307ce34c46bd824119ae0d5c1a282271f9a1fac42082b319120ccc11d8b9c856734c41b183e307b20eb426b8d69095e0db461d829b056509066988041016e0d8c1f183d900d603dc84c953709ae35a4257891681cb0a54064894300824ba404b83631a6235ec0728cd700d603dc84d962c81cb0a241a2822700ca4742064d2e919024ba45728d4725d22b9404b80e501920f641f28363062a0f9c1768d31048222dc0d84241875a0ecc533819319ea012410a816a81cb025c9748ae5019203941b183e307b2135c1f283151ad209041768d4684830ebc1d68aa3154a10dc53740e586c60f8c1ec84d707ca0c5438686ff075a31d463b8c7d095e2aec4bb8af515de1abc33240c9a5d232042bb809725d22b941b18127163e032c05b80c91e7a351c1ec83e5062a)) (q (ReplayFast.packedGroup 6 0x520a681c10f295504ee6a993ae80f301e409d8505030e402a28ec56f0a3a43d2680c1190a6e5c02674c01b23912b065618ac70d3a2b0266dcf2104563ae2236c46d058132fe550835899271284ac04c898be607ec96e4c7d89c602dc10285f3284a15649ed93070c62141a63ac5270b1531962628282989717cc10085fe9893040cbd941ff8bee07fa623c0f922b131060f69021211130ee07b94aa9823404410680552a1e5b925eac62d0a0d2ebe20c933697030d147e94b47820a005259dc33302c92ce68fd93cc963f01c42838679015d2c4e3f2886f11164f8a1a8c7d71f8e233c1a84aff9f86071257dc6d120192bd610880d095e71b4c2c04859883a540442c844a957b088499148498776212417a43bf87f6051c1df4aaf8d2a18d2550c0f1094203ba522c0450582103418391632c7124262b995ba920304449f4480d8b46060c09f441b80964eb21b4c2050be615ac85781110c0612fcace430d955e2a9c1b48aa08373203441c910c836f020c6c1416fa6a654ea064c0c902de0df40db8c81006a0c341be81b721c632020dbc50d2362020a0b7c37d19ad03260b780c919ae0df466640c9810606dc0dc837d019106e604181b51a1106de04182c50fca06dc3ef87d70f7e3f1411580db01be5d1c02c8341233e50b463e41b7858a1f9406080c3000a000400380db036e06e48d4437d80a60c148374357a2620304061800703be38ca162d1310182001c6b5416f8042050e36796a8818f14b42f2409780ee15cc2834055841a068c0b740218042025c02a80c71aae06fc04180c71aae0b1465883ad1902314401a82bf1a8e03043ef87d70f7e3f1c87191c719ae0d0408293c8818f0d8c286808307ca0f8c0638cb106fa106c0a1806b076e433c68b8cf511c2087c1ac80ec82870df41b183e507c60d5c66b834512120ebc56583ad1592031c658841b120235ec91788d9087a1f946b49131275e050a480c9011701106e1b183e51902314485687d727e63f1c8718cd686fb031c65883630a1a15dc20d8d4706fa32046288123215a15cc03b87df0a0e1b4c460961a88375b3465840c78106106c08580f91902031c66b8d4700b20d1462c8fe2883715b47fb89db1ffa351c6b48cf5084203260da8d1680ab025c010808300aa32c42b682c51aae0324640810b25023fdc4ed8ffd03ee351c6b48cf50842345a162c3af24f20cac088820f03ee2ae48a08d68819301fc1f283d9075a0d8c0638d4728660c5417682c519ae03e40648aa2858b0bb452240c994ce03e467a89db0835031e32a80c680ab008404b80c900aa335c9a582c52ad2351a02ac2c51a8e03249a587d710da1f7c3df803b028202f455e8c8100aa1fbc6bd8aab2fda54ea55ed34b2262222c080944b1aad0df6022837c819333d4064804f01060eccb4342c5858a355c226d44b0da6222c5558831089903266a38cf5157a03246ab4abd81060eb41d9820d157a010c7f24abd875a3204a8d818b02dd032667a808307b20324b3c4aad836a020a162c3ad057f0c941828655057d031e1d883ad1fee0cc493d80c70589291602c8a4484130eb41d980490411299e2b680f91ff9276e107949a9353512c9b088ce921b57dc2bf47ef81720ec41d984e329b511d62e885e287871524377437d87620eb432a9314841706ac8d041f9a2ba020a0dfd16b010502761d783ad064e276a04bcd8b00430f941f3809d01b20df40108d65068a025c68081bf1926016406e87e5226207e454b856725d601f20fcd0ad197d06fe1be809708ea340204bc09d06fa00846b2834501b2025c1f283e70ac606fc649805901ba1f9481485b7226201f4a0685ff152e077c4718cbe837f02741be80211aca0d1406c8097010645740df8cbf280200ec18641bf9aca03641f283e312862e0465f80bb06ae34941a289a903ce0cec10989508043008404b902880430df404180211a4a06d60fd8c188043025c0da83ad00420ebc56c837d010606fc65f94ad03f106fe1be81b5075a0ebc0108ad907ca0f9c04e80d9012e13841d883b3121a00c403e820b1aa2365403284db007a4ff47e380db036e06fc915420b87860c840fcc41d1ae906d604e837d1b2a0194041811702222bec6494021813a0df46ca806509b6036404b84e101060f941d883e7075e0ecc010803100fa07e453394ad064232fc6a88289007a03043eb8fc70f6e036c10f87ef1a4a04bc0df81b51a02082c54147ef875e0ecc3f74a6786fa35d404b83e507c60f641f384751a060ee46a8830320dd11d604b8083033e31220fcc37d013a020c1d683b31fe60f0c65f8d5103f235d41dc94351a0107e603284db07ca0f8c1ec83e7075e0eb4264847503be082c0fc8d032fd63492010c37d1b2a0df405b8cbf004202740328af51fb2324a1bec565012e2ab204ec09706fa2af4670809d246231aa04ec07f013a325c5338a96813b488404e88eb8aca23aa04ec07f19b6027255ec097157a2bca04ed25505c62bfc04e8b391ab90276287803505c6030455587d70d9a21b4a9d866701392bfe1d883ad0cc20b0a579c09709c20ec41d980b9006201dc02b82e501060f941f183d907ce0eb46498d951aca143c5798d51062a00e4176808d0f9a44c49d78cbf01f2159c8d38aa31ffa083c68183b91ae92bce04b84e107620ecc05c803100ee36541728c9300ae) (q (ReplayFast.packedGroup 6 0x2d1275bc40f09260f44731c6f9085937ee36886cf1f1107462498d6704de090c0e884d700ea0404018804f0361359e1479008917f3824ac242d582c65442168c2d505a1105620a9475014a1ef23aecc1f1ace3d1c7bf91591efe4db46fd8d671e8e398c01a931f1de21d7405a92ed1e3e475c2f681e71d6e22fc7c09329a2e64ca23aed31f1de23dfc2b18e6326da37ec6b38f4725da149c3ae8f1f23ae3ada98fcf7f1fea4c7c29480b4a63f4d1c7bf48bfa6da37ec6b38f47183e42dc10f822f117e3c7a8e9c04b23a53e660d58f989ecb06ac98f4f01835601c429193f69acf3dfc9a6856320b63c042938d669e03416c6fd934d1f02307c6068ff522a6398c7788f652fc202d49f58eb71e024b129a6cc1f2a6602d47bf85b720b61f6428a94771bf63bc473186230326310410f8227216e3ada407c22121ae203a8d7c03d2141307e60f8e631efe01349a68f7f183e398c60684f5183e398c9ce856b1ace4e7405a8c1f1cc6042c07b8f47235e3ada9cecc1f1cc634a47bf4c1f983e4db682d8f7e983f02f46fd8c1f1efe4db475b811f25da3c7c2938ff523ae3bc29b6cd25183f02f460f8f7ea6b3047c9a9c5712091307e05a934720b63bc405a8dfb0252048c731803b183e4bb478f85ed1f2e45cc45387df1f02087c3df9029231a014c1a091c71ec9307e7318c1f0a1e3e0497685b7291a466478f86371aea079c3679084983f307c0f392ed1e3d382e2a08e0aa68f416c0289347269b40a47c053478aee3fd42b184f51acd4ca62878c1ea62b1584824512d8db644b2983c5c52cc14c167f393faa5f720c442792eb868e46ea973c04101ee034a96ec2b108190b461688030a5ab1b64ab252cb8db21ad295fd7a902a14ace2af9542a5274dec6ba528da97e199c28b8096a5131e343005283a3ea180a940c191018549b62a1936ca49f1c6ca0a92fb11a91ad635a926d0f0e194435946b58d6a1adc3288645249d0a9e01c808885430a9c00282a0a4d720144189740a4a31074b338289296148ae7b6841d1e35489e37c87050cc9488e24184851595292610a8a489c17400c21681370bee382a910c3e907b60c5245dc0f7117542d611790b491fb1fec47e52198b76442a8f2c0652715475e9338fc322514726be194a0a20319bc55750258db64402649c0b3015e01bc9714a498ada0ccc5244c338e0a1c1c2e883ef0ce51036206950c98570b4c64947778eee1bb43bc4c298ae216225fbc1932cdd2f4617686d317ed2eae38d902528292e96242848317a12e8e5d18c29174a186c6194ba398562e8c3078baa985718443098c2aa3830f741f791bf949a06c28dac0710a32011c8ef80af0baa19e4b9551af80ca4a2c7e388890a1a4dfa8d0c4db00be143cab5519f9fee49ec1088126a22f4a2c9b094eca1e303dca284fdd80720bb47ee50a78ac2429a837c22321e13e6e2b492dc961710fc585436992020da27cbc03b2df522ee3f788ba8267091c0994f958b765b72112c26b2c8505ee112817a9f0b00dc88b4909ab7224227b8c1fd23690276107809c9eaf04dc9824af583da3e52393c05320dd0efe39383be878f15ac57a430986120f1a2fac5f528493cb610696e49dcf0c94a404ec7880e544a739c17d27a134e60418d389b2f00846cb4e0b81764b521e5d635079535d66ba80b51a4a35d405a85331aea02d42ae8ec7235e39cc7738e0b1eae3e147b8919f1e031f9489893ae9c1739cc7c28f971c163e6c0328f010fca3f8a780cd75016a2934780803b22622014062926723423cb2705cf851eae3dc46ba80b52eaa521c366811928b6382a7abd1531f2d3b9e8d78e731d8e35d405a91bf1dce5c847ab4ee79c1600d402c8d75016a091c94587e522623e5c5268ee7017d46fe6ba80b5023628ca8d7d2e91f2d03861a780e0a35307dc8e95151868a500a853c56f01fa51fc04b505385da00d49d78fbb0fb6002ca774d7790760dc26bacf97235235d47058047205135d68538f5723523e5c28a90531d8e188ca2b85cb0ae602e46bb8d750fb216dc8148c0d1e02510400d8e73032631346208f2d043e17cc0ee93cd0eca45d2829d1a91f2e14548538f570fb230347808e7328ba089c82950a79f2e158c8d491af1ce647047e291bf1d8e454470592eb0a2a16dc780915327263dc479685ed214e087c85b918d020a0d047c282ed0da63fba8e0d1af1ce61f5c7cb856323524bac2db90291e024e4c01996fb1e5946fe8d78e731f2e158c8d48fc525d616dc780939324ce3cb28d7d1a921b63e5a8d4cf9723524ba473951a99f363e5c8d78f57237e382c2879359235146fe82d8f96a35f46bc7cd8f97237e382c0d78ec722d648bc7c251bf9f2e143c01a805f15cb2b944714ad595aa022a8d7cf9723423cb40f391a98ac64b1c78051a183be46128cfcf57232b089c8c148ef8a4623ba8b9c50f0bda5bec45387d70c225cda8b3c1152eb143c696f862303c2064c87844d389a649428adc6cf0d8d229603888a4a2a303fc8df5143ac36025a8a0c0711f9544de29890baa19f00e4176808c874f19141d35063809a23aa806c52d0d213cf679e971a9fcb428479ec76b1c671354bf24d958daa3f9c2bf4d6b85da30fa6a8d1af1fa934f67ea906711b134de2a586b098eb156c63a4d2d8aba5472695c5a727450b9e07e82e69a53149c6064d258ae2) (ReplayFast.packedGroup 6 0x34e13a950a813703340ab80eb092e074c75b8997016e15ac2068275278241fc0af8d670dfa1c4c39887c300fe011414a85fd085a153c04d8361055a034c05385db09821742261c40705960bd2260c4c10b321d1446d887b098516665d486131871130e27a84c30c26144461244c389ea14445d044c1980e2f1c6188c2d0596101cb1b893c813701c404d96c6881b15ac0b180eb092e074c75b80e3132e571430085ff116e17bc13c87a9167a17440d3918d024e1584baa4385866e035a0e8c0b51c0a143c7c940cd81d6125c07181d1132e0e142a081d903ba41fc0af8d670e621f0c06686ef06761032066c0cd081b0c2c92e4385932e0e149e0840c885b0ac4a3a80d2881b17cc2fe438583a203ac24b95e086ff2a2c53c861315210b4629e859882c7077c075849703a6038c0e8899705a20dfc4eb81630c021e343d4833b070a1034216839b1c8207c4788442d83ca07ac1cd8e4c881b1d741cdc6d1068e30221c2cb451ae9058e0ef899702c6180216ac6d90f55058e05b81d101d6125c0ef837f13ae058c07182d107da074c4cb84a7081e0eb4396950d0f5249ec45b953f24da40742b5931d055a0b542ff9197012617bc8a686350cce0e14093955700f90e160ef918d27e217442ed850d070a10341cd8f2103ca3d22206cf3103ca3d6a1cdc6d32bb65754b264385983e35d405a86d1068e502a1bfc1df2b890b4626180ea85932c041648a9f0c1e2a62164c6110c262c0a075c40f01c603aa0e9c0e3081e1254075c4d717225a8a071c0eb161a055c29f8545081e038c45f82c906fe1f0c0b181d305a25d321bfc2c901d62c340ab80e30a7e151414784d506c10b261cd85d703a23fec586815705920aac206896086c3103c16a80310f8601140d842db8c66148433942c981d62c34071853d05b603c407a827905910b6e075853f0a8a103c586815701c622fc1c2837f1cc61a2a071c39b0bae3fec586840d01c601d475b8b3d04df09bc164c497047d038e071849505b60d82071cffb0982038c14a842d081a0d8c4cb8a7a81c70e6c2eb81d11ff62c340ab80e30556026c13c899706c6103421684c1052a103c0d8852100fa0b244af8b3d0f4a254438c946316a62d443088b3281c710347fd839b0bae01d40718960898310b420783ad2b0a405437b8ff905be5d32216cffb132e0c14a87860082af103c0ab842c855709bc70540eb8dce03aca8787ab081e405426086f90f4103ae14a8ffb081a0d8c4cb897101d60c144a640eb91ea2a3c0d181d102ae3fec70580b901d6103c1d682d5117e0aac1478ff90dce55fa47ac0eb151e0e6c2eb8971052a055c7fd840d06c6265c182894d11ea252416a828f12c123d61c183851cc61a2c47a8e0881d70c1454781a30736175c0ab8ffb081a07444a982db1d6e2cf40758e0a92a7265c2068ffb052a074454781a703460e6c2eb81571716254c4b980e31c1525ce299812100ea258675b8b3c92a70d8c53d494d929a25844a987191cc6518c166896a92a7254c4a68cc112c125c65478ffb081a0e6c2eb8b8f1712257c75b860f1725257e20681d11ff60e6c4b989710bae2e245c781a302ae0a3c16a80751c1618445a1495197062d3c4358b849293257c4b88949198225427fdcb0d073609d40af8d67043a1f0c2b580a71141359e2078d6697173fec20d838f0f86058c06b4b0d83a24b6c547c39b081e1354547440d8dce1032543c1f103d63c4a4b3c28f05811036207840d150e561439883d120120fc40ab865b0caa259c0ef839b132e2c3426a901d1c12026c299852100fa2e2c6b681f11a69407629f854f0bfd40261d6840f081a2a1cac286490e6245341e881570736077c4cb85d70c021694a724b45adea2d12206c1df132e0c142068600950f55fc2078a8703be265c1d686010e5a54340ba828f1ff12a1e543853f0a7a0e441bc8389071e259c0ef839b132e103c30095c52a1a058c15c82ad05aa026c290868b03a65d5c03e849701e53fee8f18ffb0f852a1e54381df1f4f265c3004a8f8a7206c2543c1df081e543415682b9207a1cb41c8838912ce265c1d6957f0bfe49b42a7914d0c6a074c7fc49678aaa15140ef89970bfd0e6e1cd89970a8a259c2aa85fe94ff0b2ca314a7b94f62a1c53f8a8f19830b2c6604f81802a37aa7bfc0151ca53d1e3a0868e9e3f19cc347439b8dce0e6a586c8b7071e54fa1cdc39b0e621bdc1d6869309823e9a1cdc40f07a2068c20790151e3e0c1434986910572398c1cd4b01961a2c0430d8a9a9e3f103c80a8305132e41fc78f948907a20e3ca9f8121132e41fcbb2840f07a2055c80a83ad0d261a44324914d0bfe14fc45f81d300ee44e278fc40f034e0f42778c73f0f553b1681695789c17125c7054eb78e7e1264b514e63892a1d0416e96a29c1747bc11d4d6784ea057c0d84b918dee068c1e84b87ad8a08725a2ce4903ca395a216c3d10dfa04fa0e9c2d903a50746207849303a2398c80a41d385be0b520e8c4932062103c5c38b45085a40740e9802703a121aeabc87151721074e818840f092610b45c38b450df20f4443581d31ace265c16a853f0c09330638c9462972340b43a24b8b994a016c6604b879cc641fa5a2ceb709262d147629002968b15242a78e0a967f124c2164b3d967a2cfc5c3861b17212cfe309861117152cf659f8b3d0c1e)))) (q (q (ReplayFast.packedGroup 6 0x1b346b0802104d610d404186ff07b20ec41d681df036a08441078d0d1952421401d863702ea50f44d6917684d735841bf8082837b06f46b0808304d60dfea16875c84d706f421a842504d6083e6b080210d36020c108833a837b1b341bf808300421a6c0de820f086a123414a826b04220cfa135c3af075a2f0c5e08437087e09ac5e2448d83be020c2468211194e1c9c658448d8042030c3ef908310821a8c45f8374841f0d1c107848d1a861c9c6b4448d841e020c12383e507c613341ac83af075a2f4c5df8ba5179e0fdc23984b717b2219c39088470775083e010869b01060f941f18295091a083c1ac8339177d12367f78083042232b20dec1bd084b0ebc1d6895f200e09ac212843f08822d22212c3af075a2f6c2248b4a837b0ebc1d681bd084a2f945ed87a70f522fb45f48beb0e9a1c6ca7e9414884b06f401086cd10ca214c4178425091612341b7883d106221545f887a717fd21568e39026905f1b343b587a90f461a8c4c7895317e910960de886510a6109481386cd068e4b94417836e884b1b344cf8bfd0ea20d1c212836f2b4e20ea429c85510ae235c476941517e21ea45858bfc837b020c12383af075a06f44298bda90cb0f941f183ad068e0d645e7485389062f842018983096d06f62538083048e008436683f71292120c25b886710c6219446b8853110a50540de876b0f461a8c4cf8bff12a722c4ad393ca837b00841d783ad08f22c2c60c89a316ae34440de929692a30a5419b4949894e0ebc041824712920fdc3d1896086ff1b3436c837f12a2254c4ae895f12d350b405a496197da2fa498893c692bf0ebc1d6895f0872444a4afc3af075a2d2421b8b4a92bb365c0ef820d042225724a9c95106fe1b646cb86cd1a7212bc05a895303be086c10c895d997633f44adc03b212d254e05a84a7075e0eb4a15495186fe129c3b589498e120f8c3d087ae8eab0194a22437f86fe1d5405a83af075a25245ee8be517e22536a0a88d5110a2c2a4a4c3e7075e0eb41d984cd0f4e34e44a48bc117be119c5a4824b172a2a8c70580e7068e2f3a4a4c3e7075e0ecc4a48bcb17f2119c5aa824b17322ac470580e7068e2f5a4a4c721282a23544428b0b17da1d343ba4755816a0ebc1d68949099a1e9c3d48d3918022fac5f18bcd17fa1d54246846707fa50545ab8bab11a60784a844949816a1e445f9437f8db2365c1bf826b131e2fcc3d18bef17ea182c94b426b886a0f8c1ec83af075a1e9c3d484d718022fac5f18bfb087a2d5c135861317350dfe21a83e307b20ebc1d6876f12921e9c26b824706fe10fc2248bed17ce2d2c1358613172d0dfe5ef8be106fe1d124a4c3af075a2f7421f8be4917f0ebc1d6843b088a2f6a37ec6a120ce3f8a37bd3af1a8d17de6348cb7193e136cafb9154898720f4232c831238d041e0838c74813b06dc04e8d6888a7083c8d3440f809658d20e1c0f9234e3fcc8e781c286c3335c3938ccc85f34b0435042bb9aba076463c42af990232c46c18d7b03b3143c01a8aaa8387083c19b416795c610dc575413f85ca32c209ec3450207316446c409b90620a2442787b903860c7204cc55f2091024e049809b08c61194207860102ce0be2049c1ab0136118c04c80930a8a155484f40998a7e153c84f40938126103c04d88bf0792026415d82af06c212f4265846108c6114c232843500620abc15b82950e620eb432a865b0c925bc429c89490dee5d9408180eb027a52d409f8fa31eba188c5b0413f9bf62d8a09ec13d0e2217dc0ec410380fe1cc41d686fd027e040c121413f8c0216bc09f871103661d2c3bb8dfb18122f2460d8c3509165d7426147779e0e39e40f68f5c8def18dc33a86e50eee1bdc17e49499cc61a44372812501ce18042d795e1027d1bde65a8d3519ee361c155c1ed2501024e207809b117e0f2404c82bb056e0d8425e846308a611941d6802300de024c03591631d6e0aac8f787430dee2cf21b0c09b08c20d820ecc24303b11bf637e813f0b5e180237ec13d03b217dcbb28731075a4c9c3bb46f78c0217640578c9300de1bf437b48f58a7e180a45fc099081e069c80d4777875a5a8c8b182e08e331da486a46fd8dfa078c0f38cea8dfb339c0f68d068def328465281e1193918ce270853f0d6e19922cfcec7080e40ea2ccd4fb0eed150e7e387f08983125c121442d8ea2101ca7f43cb8e2e40fa1bfc89f0c490d8602081648133026c2318465081e18040b3809905f313340d840998136118c232860128321184022809905f2259a04cc09b099a026c23184650c025064022816708c216bc2ec83610aaa153c2f985f1027e02641bf43618136118c2328601081e059c2ec85af0b6e175475b941908c2114c1d686030a7a151429f85430aba1da41b081db03b2008c015925d092e141452294751f6e361c6bf8d350c462bda1b0c0450136118409f836106ff3d1c1e543618a7e151404cc045013249c2075c80d027e167c2ed40e387e256f204dc40f01c6026c1f484d701d6068c81e4169925a242c1b3890282c70d9c56540eb881e038c04d83e909ae09d47d340d392d205a401840cd92b62574018409b81c60d8481e80cd0136034c0b180eb092e0fb475b8997075a42743d4837f167a069c09485d72911103603580ec86c3033404d80d31f4d074e36c86b282af2cd45b3861316c1) (q (ReplayFast.packedGroup 6 0x355c9188338854b357405082a50fca355c172920119a10a9693e8cd101420b946ab40a1812a0a540508d610106008434d942d066d02861f2829507b20c5429980a12aaa02141f287032271028614a8095014214cc04a829506720214152857101fa1632152c3e507b20c54042870d0dfe0f9cbc8867300fa1a3454b8664814315842af8338812b025405092311aad02860508ca9012a31e43f18cd10d3600846b085710131028604a869b004235849538c79054a1a6c0108d611f7a005c1f283e306b2164c0508ab4854b03f466880a1048301649804095857635840418d57012a32a41089080812b355c6b282bb1ac2021401e852d01821f7c84188210f7e090431b8f551aca0aec6b0803d01821f7c84188210f7e09046ab82952e3618dc04283e507b21dac34e8ac113822f2418a80952fad09060418289054a0c7435283af075a1dac21f82410eb90aee15d8ca91aae4a9c2b0808507ca0f9c2948ff3152e03f403e856f0b110aee14a808507ca0f646928d570a520aec31b9095062a1a4a15dc52919a20a2401e8ff519de49d47dc8d0d13d21d72157c2e32dfd083e2b9807728ae19ec28542098a4e13ba0dec1bd2e3507e607d810500b634e20e1c0fb1fe506f68419350810b1b9c042417586b203ca09fd0ad1f7e3f52051c339156902861a3834f19a10216372808501421a1c05140a18142358404282e30d9a33741a5933306e2000402c8065107a323c6c891311286030465d40a38142021417186cd07ca0f640518cfd027e0c548a98d82827f02e46b083e507c601ac1a38371107a44c49a58cbb008203dc1ac890b2131028e05080850d06200c6c140a1810a0b8c36683e507b2020c33e86830d0e028418a813f0146025c0de8175100631ba0deccf504120aba0bac6cd2176200c67c94b71935028e010869b010605d40de90bb0856014cae384ef0a7a028c84d41bd9aae4bbc66b417598f231ac1a593451aed04fe36680850cfa1a0c34380a1027e0f941ec831501060b8c1f183e702ea02dc02595c706b206f462881c300fa03e45678d568387012c05b829507620ebc1d683b3055224644f389fb1442032c813843d019906f627180972132015c6ab944519ad05d6157809719624d2c3eb8fc71aae32044678cd6827f0f9404283d90d9a008434d867d0d061a1c0508315052a020c12382e3075a42ec21580532b8e13bc29e909b0146025c09f8175067610d40e1803b21421dac10781df04e606f20e1cc69196e00dca5c41bd80764d2c84290a10fbe1c74420837106ea121459684b7277a219c43088470c820eec3148c4e82eb1b341f283e30e1e0f9c2e885e306b2008434d808301e60cec133822f041e1dac2fb803b214104fe15d8ca881471c241f283e307ce048c03e8503067617543d084cd0f5e11cc14140a187621c3c1f383b30142138486e853d0a8a52f4051847481430b8c185808303f202846ab8cd71a8e54c465840a180d603fc04b813f0dee35ec1db87d709b6569c68b4085837a05d40508425010a020c0e1836181fe3d920e1c02101060f941f1835f038622c445c8837218a0d8466b840f9162220400643618e4e0dfc9a58ca7233a325a0e1c0212e3218dc0e1840f06c24d2c3ef87d711821efc00692e5199900367e3834b119a3f8c06f86190019103e041810b1ec90d86010869b075a325c1a58ca7230e0ce460141c3808a58d2042c425014205d40de86cd0386021463583610a1a4d1445887d7081e4d2c634440f80425c6431b81a919010d866358d9500410216010803705da02148aa94b30a1e2aac44486371f8e233c1b0408585da008404293952662222c44490651f8e5c64467863706c3325c2078ccc810b0bb4010808506c23f8c1a587e50fd6419446097192e36456c38e94a3091b18a445688830c81070e2128021014205d40de86cd105e070c246885305da329c42ad7892159214e01080830d9a31dc634803f2d3e4ebc850850d0fbe1dac84188c12e3218dc42980970cce1b148ad879b06821ebc8c682712791214e286870d07ca3c7a0e1c0210d36020c42981c31901214e04180210d360bb40e18d46905f00843938c81091a103c02586370fde0d346bd448d8042320401b808319620abc856969f0ae601dc3ef91310a1a230444580972942199c362915b0c16184c1a088a7249a345a212c175037a12342128c8e891b416c6c1437f82163e62050c175037a0dfc67e84250142323a212c2ed1a9e1c9c6c1437f82ea06f43668083004250b40da837f03be08341088cf319ca326c8619281226218dc445857f0a1a109463788e919e910961768ced0e4e33d21bfc0830d9a06f40ba942d075a015404180210d3633cc1bf86a30d421dac31b8b65067645742078c6f05da33b21bfc083036a339445888b91f8e43148618c9b22ba31bc46782ed19864e94676426b916220dc972420f875e0eb4266847882eb05d46778d6101060eb402a41758d9a358413581750282008404183ad1832343409781e9041e15ac8ae8c79006e0dfcb8d88b50fea1094a1e89551a560542212c7271aad0dfe041915d18f200dc2b58c191a1a07a4097814100420eb43b586010c06169c2f3837f11621fc435081510c6e103ca1e437f83d23f143fd90fb087e2552107cc191a1a07a421a80210d3632a401d90970ed60cec5b241758282) (ReplayFast.packedGroup 6 0x3c4a330c03903823c4478b86d30cc252e478a466183823c4478b86d325de3a3c03f86611c7a04a4a7b8fee8cc3082478c90631e25163636892ee84133c4c104850d0cc238f40e08f11035218dc135c26b1fa9082678981c11e221a3478a86a51ba600e41768209187e3c5a104c68d1e2a1a946e9805f03823c4417686611c7a159c026852904121bb436894451d1e15c42c6868315511bb602f81c11e220bb401c80fd011a290474746a58cc238f42b390dd0c6e14c4a3b868d1e2a136c02681c11e22341c68286d10d4a3a3c07b8a0d21da01ac78b8683015a5c642ea88b121061fec62e88910af718242bd46a58d1a3c540e0813d1e211a363308e3d03823c4428b81a90c6e1a346e9947d1e2e5c64459944a8d1b198471e85170352070478882ed0da21a349778e8e8d1b070478890a7012e3c5c33c867517a119860e08f110cc2374cb6590ac8cc319842988f128cc307047888f13275e1f7c8418fd50c6e23a22fbc637269d07060e08f128b570f54b9641c18382416c6e945458a62454a28fc10d089d07060e08e3d25d23c4a0e0cf1303824ae478c41c1806a03040e08f172f123c4a0e0c53303825e5c6e941c19e261ba4bb08f1500be147c78c855b03823a3c8b38e3d215a1f7c3eb90831f8e21b47f88f6f2646185c27f948d0c6e4a8228fc51f2ac6374a28fc51f0ae23a3c78992250fc638f228fc6e32766149c78942098ab6082225bc04b01a112ce0a2819520665052245c40304924f1222fc25710d24f1a212c6ed0de616aa211c1cf20d510860c4941c87ef117c99543b7800a03121d9c0fb11410e8e93d856b0cc240e48fd85fb2a050e7e18894cc86fb3fccb1591a6854b086ca4d41bf8ade147c2c4411d80a2027469883af15ea078c67a92db1a2d027602883ad013a015467a409d80a20274a168d68813b014404e8cb1036a345c7cb87d71f8a079c20e85ed21f5027602881b51a2e06fc04a83af075a027408e821103d22dbc6a3423b84424aea0fcc161036107561c787b4837f02540429704823b251404a40c9869e00f47e94051a0b6014404a808501b6014406483d907ce46fa064c0510a52021438783e7218e16dca3885dc80a30254028837d023a03240fc8021037e31dc06087df118207549cb8d4c83ab020c082839f004106fe04a8051019207e41be811d010600840df823b01821f7c4608105054a07541cfc0770ae64f2428b850706820dfe333915a83ab02540418105048e008404283a3075a319c14480c10fbe1f5c3df91c7063a0d04245841d084635bc26495a7073e245426f84dd121e0b8c1fb84b31f76219c31d86f4837f04141d783b3037e08bc2a481d501e6077c1a0920a8477020c0828c7101821f7c3eb87bf10da471c1a093c91a3a136c28787fb27ba182483841f980a2323c01a80c1047616dc57c81f91b2d08ee1be8d4f0476347c0da837e84770df46a787df0f7e589411d93c9002a364211dc37d1a9e0eb41d9943519fa10844b440c9812a08ec0da8095047601441db80c9084a00841d683b3286a12dc2a28d090b275e249d7454583ce330c6768fc9275d12de63881e718dd109604a80510042523431b9280876f08ec66e8d1f191e01441d683b3286a475c67e423b80a202f404181211a72323c66e823b00b2077c4bc8d1f255a1f5c471437f8106323c69c83d907ce0ebc1d692db13d206c467e80b503260ee4536423b8106337469c83e307ce48ec68f823b03c6088453c411d806a00f463b40db823a036a0dfc3af07665ce203ec52703810146028807d1976149c028807d1976156c04283e507c60f641f381c1192e3fd464d81bf023604746348ca304864b1491e89470fca328440285ed20b907060848fde837f014403e8cbb010a164203ed16700f9036e293859080fb3ffc69c807d0202070c6478945064e353c05a828900722dec68f841d063a20cc3fa90d9229e33f203ed0db152e0f941f3807d103204346a78ff3064e02d45bd8cdd1a720f8c1f383af075a347c11d8221083a2ecc8a783b919f901460418fff00a200840418cb701b604143f793c900a60d0465386cf2519036e0288cb7037e036c63441bfa466020a06dcc9700b22ab406d87e51815036e556880507b20f8c1f383e51942020c1d683b3286a326c097943b1ae207a4a168cac80a3020c0df804d00a206d464f4051837e01341bf8c97008e31a402f80511936014c653803309b6026e0978289236e026c3dd87e51066036c0e0831c86ff06fc023804d18d2143c00b84db0042020c042870907ca0f8c1ec83e7020a0edc3d08ca10d9e17b442794c710de14b462f93dc837f06fc1be837f194e138405c909900ae020c1f283e307b20f9c1d683b3286a06d464d8ca1025e0404634803909b60ec62f691b686ff42c404141bf89ea020c1f283e7037e2a5c03e831106fd06fe27a83e507ce0ec40df807c876313841f283e307b20f9c84c80bb1942325c172c0650577136c9cc40a183be430204ac0951a8202846b08083076233446ab8053057642c465442bb812a35040508d611aae27f463c82e51aba143c02f82ba8763355c17283e507ce27f406c807d0142358463c8d5d0a1e017c04a8d41152e0aec65442e5812a35041fc8d5685771c9c1719254814302846ab42a58bda3fc43eb40a1812a44bc6a04095852a025405082a51286))) (q (ReplayFast.packedGroup 6 0xfc7dc471989321c622d6c6970ef50e1e109909e81cf0e1c07343a389b641ca149c29307450bee32d85ac85b70b6416d407b80f60bea295c52b15c5306e01a91649833146c63e4351806a0d42040c0010101302e01d91768a831504ae84c078bde560a601c6d92531016e123805a980300e486c4bff83c243ca5fecb7b2bbd2fee2a995c2877b06d48be42b389ce138c1594145886a244448383bd08ce051447c4bf9af6a262a5fac22b03811c662a8854f07da124c38c4725859a10dc3924bf388b6449a5f8cefb1dae07947704bef97de047473681e91c852fbe77d8ed703d638d25f6c4f714a12fae398866493f300bc00f872913f12fa634e89bc97cf14fc00f80d1071e035a5f2cf491e42078477947698aa2153c27283ed0932124c3b4904c97c72244420964c97c35f2405a4bdf803e009c80c4bdd869e0d1c75c4bdb8042360a5ecc0f104e203d23abc73f0eae43525ebc99d053627c25e9c0350a1e45b25e8c09d036d2e2e55e822124d61f924bdc54f17150936126898104b225ea4b1c96b09ee258a5e7cfc710da5d8a5e6d25921c92f2e16b86729737249c35e893293f31cb416149e58a7204a221ec9f912b22e6c21e92dd13c92f2639983d4978f279421f89f8978726d421b89ae849b093c1268a0a978326bc4d9843f13912efe0af89109767245c498844512212eae43a87ed1fc52ea69bb8416974b04749944ba1835614e49fb4a1385120bb48d04a05942627d421b8a04973725644fc844114252e660389778972f188c5cad4a117274ac44444b9183e60f125c7c5630b6e513a5c5c02d03ae116c0ee47798b5e17f237ac6f511b1169600b801b0b9616942a485048ee30e3c1c480b28c7f1b44a22834b00023fb2212c8d5110a225446d889d0d9a1a743da87790ee2102c21a86f1084a18fc0a0829507992e261fe9574828f051c1de4b85a06a2d0a5c1c09d00a234c25b7c49507062d9e13c90d096cb129c366836b06192d8677081f31ca12d5e207971a968f04245a34b55a3ba0302243c177090e212a231c46320552d4e1b584b4839f073c24e83f696a311bc96e442388b6108a5a7c2b129512d2e13a90d0968b10441c484d69687121425a4b3d8816118426b4b358b6e18021fdc27704e22cf21dec3fb077921267658f9f1f1204f47ba4845908a047459a8e508e4b1c9414d8848966b07847214b33a0c25762596c7df0fae1efc8dd87fa961b121416583ff258509be0be826e9607080499a4b01919e0d2c9794af78db255ea3bdc6d90ef61ac257ac4af03e23fa2575c3451702001400083191f823f8a571c04722692b3e3a185e295974f0c9724ac189b64e8a558c8032002415c8c74aaf850a5952556c32f246d2aa62f893d30c092a662dd96f2818f068c2df80c693fb04746e1931b1bb504760a081ed03ce070408e89fd1532372254fc6d505f12a663c88ddb152f16dcb5549fd93fa07b40f3916b038129b629e8549213d27f64fe81ed03ce070401d81f303be29b2547d3e1275d29b606087d71f8e416c79484cd14d929ee0c385d094db06ac8228283043e03fc8c18e96948b030483693fa94833d94506c2332a5527f60f3905b1e41275e29b81192a9504760f681e7038207cc0ef87e3023a275c6968e9493af15746968cc7198a26b4382870b198a331c31a8e969383481c9bb8c64823b04740f381df1a46347c4c18f30935b573cae985af0efd268e8a6930a8a071d0c3a08502933f1334bb9498f8da6199c37b411d83ce07cc0ef811d131d265e92386d926cd263e7948d111a26260e86085ef0be218d208ec1ed03ce070408e89738b6e50c24b8c6d5004118d68ba948c853347ec14c45c38ac617bc2f8917509d6170c31a495f8316414a08ec1ed03ce070401d81df023a257c286850f1a2e346c7908f2f12d23ccc06087df0fae23047e387910daa13343d788cf0f363a5c36289618cce305a31ac5490aa6453433789610c6925a62b48799248e573c301866f0a922abc4b0c0250a0d257e08e81e700765544790411d83da079c0e0803b0282077c1b1811d12be2584b4f8f3292c3143c68d8f2f24a622b474b495f89920ca43cc95c1286e1b7419495712b661a5ca7c951683a71e3c0e945558bde15542a483a689630854258495d8816104416147838aa214fc19987830d6d25562708ea492a714fc2a3904892930ff45d547958ef61e1c86a47838f061e5486a4947a44244fa4a2c72d07a1245607c89da921f080c193908082bf057c3e148ed8ab613aa46bc311298522fe19589fe904708142f9856b022a208c989409b807e026a459c34f25e922b61a78fd3000a00047f0831880fb156c374807c914f169c98648699faa22c445c8fc7218a3f8c00080c090cf0804432c5f321723d5c121486180e214940584357826e0d5a42bc3230385214e176858c908f143c92040e781ce0d6a417c22b225217b4ab64819a5fe44a2215c65b0a5a10aa393d4d9225116d609c804f04320f242da81728e1b149c92d4703954208fa37bc347297d1a96198953e838307043528f0e8deb3f1c444944a8de7047cbac46a5b0023c4a330d6992159082636c92628383082478c81c11e22198417686a48ddb1b4c3aa466184123c6433086a59ba648c4789468d821e5d62330c2091e32198434681c10abe01fc9ac97588d1b082478c866123b6) (q (ReplayFast.packedGroup 6 0xddc48882b3086e244c1d781cf202e1c4447f89330e860b2a159c0d10f121e4427082b2877703442a7853f09c223e42ff872b0f220ddc4888443056735a4159437781a21df43c4879109ce13941d6871107c225141bb85bb2f610dde2a7853f278241021aec72d0eae1eca167c45d14050b2e30d891c856700bc016801f004e247c068875705950a6e1f083ed09ad07e6068802f003e009c01687a5053505160a28c1f14b9051636086c314a10346167835d028a0344167890312620ffc485892f080e1c543a388d511be22143e383bb122e07e447c8447091623fc25087af0eea1d2c3d041f9859e240c068814512620ffc48583bb122e241c4978715080e1d1c46a888505661ebc2128bf3122e24bc489875109061c7c9de837729a6246c123848507ba07e2212c4350876449c48943bb828a00bc00f8027005a0eea1ffc02f003e009c0168365122e0eee3d3829b92660a6c48f40d192620b3c4818145005e007c013802d0db224bc203874911be1f1c212886b123e03443d382cb92660a6e30988ff0c1e132c48e40d1805e00b400f8027123e0a541678903125e101c49882b3122e1ebc7d988ff096a244c14d8bb301a2241a14dc29508b61d72068c53f003e1d8c22b842f01a20cfa0a2c2cf028a240c498892d122e0ffc3d6892f0e92237c3e38b532436244a0b4c2b914f5034e0698974828b05140b48461120d05a60b4814508160eb416782b309ce138c26b83e90e321cc49664169920e0b3c0a283bb0816108c0b482b305360cfc481893112160a54165886b125d0a6e0a283bb081605a429f8ffd079a0f4414d82950e26242c53f892e8777051420583ba8847154429f86b1263a1ada1ddc169028a0b3c27384e3120624c43d5892f0c223ec4435868b052a561214dc2cf120505a64988145059e291c20582b30aa2153c29f8169092a241c59e8461263a1ac44f9829b1aea244c22088f929e617f214dc53f003e400c19d81f701a105160a289310d060b3c5238903125e244449188d5120e221414d84551616244a14dc2cf120624bc203814512621a0c488892311aa407c14d83bb052a24b448382b30846244c3a8924f0daa163c05a4423a24e24cc19b874d0d36493a14dc145059e241c0b4891112620acc0138547140a10fc489842301de0d6a0a2c2b305362f1c14a8931125a24bc4888683028a23cc25d8435140a2ecc21f8b4b0926244a25dc29b178e0a54496892f12621a0c1678903028a23cc76388df0f8e241c1ae84070566139c271875d09761a442ca87ad122e3ec45a1890a8b2b153c29f8467213d12ee1678903126224bc76388d5112a00bc00f8027005a1ed448f84c7099a16520a2c2cf120624c476384250b3e237c3e388d5203e241c2038911056640bc48c867717361d744a48145032612ec48b4b9b922224c415984e709ca10d421f8913066e194480b8b9a978f0b3c4818931125e10944354bbf859a55e2502c9311222112447c492594b627c42228a10918b2314502429b859e00bc00f82c30aa214fc35882b305362efc7b5429b859e240c488829b12492efe4f98930948f240c496836b122d27b65df869d148e409c4f64bbf93e2409c52c4377804e151c1bb445b88b6241a069c02f003e009c01680d30d3a25ba53dc4e709c22faa22dc53f003e116c068833893c726d422289ae918b278c5e342d38da6249a167c8c505660b3c24a90f8859f0b3c46282d305661eb4251835893e7249434e892c924f37ec7c548c5859e2312490c347069e3af2462c90b125a2314390c4e709c62f2a36bc4bd06751a0e390871513e51216017801f004e00b448b891f04b223ca167c2cf08221e9c242893289a3138476044858cfa0214017801f004e00b4493891f0d86184c485860f11fe30ac48e4377997e0d6a167c2b3004e151c16780f1154243e2167c91706ee1b6434186870cfa0acc017801f004e00b42688931124e246449789251862100c3a388d311560d6c48582cf090a19b41a584f7123a247c26588ff04a24ef44aa8435088a09fc5df828089a31a1c48c82b309a2245c33e892706ee1b6427b8931125e2474618840309961d1c47f88df0f8e3ecc49045d785a648841af44d189c2138c7c344cb89ca138c53d4377920e0ac448b893112220a54b1e892e85ff27245f489c485670acc37382ff0996134433c8927060a24b42a884e717361afc485837709461e8437c863289a3139c27186730d11132e15986e7125a19fc49386bf12160ddc483442589ce138c16582cd12163ebc49342b39262240c373892d125e3b1c38a83630f6a1eac26584d10bae23cc15989190c22518c14a86d70cee249414d8911202a1ccc212891a8daf1b9c3da86d7121624b4462c6bf124d1b5e1bc89068c23139c27182cb059a242c7d88926856724bc48183630a1a40bc15982cb1215175e49886e70f561ed426a84d1005e00b400f8027123e240c496892f1d8e235444a871506ba165448c82b30af2242c1658ec711b623141b186d70d361c54a318295185916562ec85d712362474308859511fe0504b9d4c3189ce1384389871d0e2a1994523435d803e009c1ae4c2d8dce153c29f84e10bfa58cc2dc848e984b05f42604a318c2228c260fc6bf14ad2fde35e89d893c7111421d89e296a70ffc241843b16a512d6241843b09692b8e01b8bf68ef7) (ReplayFast.packedGroup 6 0x36046c2807f09b2144c43c887d11ba0ffc3ef87d721062304b678ff127f23f542f4871d0d76226431486c50c1628ea1ffc4e1004e4ebc8448f752dde3c12127c1610d9a53b44448fc7254a0ffc22f81610d9a1384a76888b22622224042824f2112118cb588efa88c7153c29f8791251e180a127c53f09ce138426c84e5049e32d43bf95992b4e390a22fc54f0a7e02f412784438436427a1ffc1610d9a034427094ed1126205c44591310c461b9c27390b307fe03dc75c8cd926862ff474b43ff82c21b64373843509c205840428cb51cca0ff425789b914161b5c1ff424f81a2138473680f709a103360b086e504de03340cec623143103360b084e10dce3e2413780d11432033405294111272132c127897c819b28641378161003e139401384e3016206742e885db142e183c51287a7019a281a212c40f0d4110462878da6856708441fe426f856609ba1fec54f0a7e180c25a901c85670acc0b0808509ca00b427193e507fa1d0c2e8819b082212d42f2441189ca138c2e883df0e86153c29f8387003e00b4b438161010a034427385fd2b9e16e4108827707a21ebc90d88c509c2136477d8f29181639b21fec161010a034429f84e709061cfc3d185e304e6573a159c0d104da0aca137c161010a034427084e31eb234d43728f5b07fa132c208850f1bd2178c2ed84251ce6029425a89d3132a4f5c1378a08884b13842718f591eb6132c20884f702c21b3426c84250b021824307968b0d891096445889111821b1430a8b9e8823058436684d90afe285c445884f0c1228621fec4e10a8e009c0b086cd0dce3d243728f5b07fa255407a834109b2104457989811116224442788c10c321b22208c4e10a8e009c0b086cd0dce3d243728f5b07fa255407a834109ca138c20884250e9a120a212c4d90f365a2c36444118a9e00b430585ed0c1a26240e0921b03b90ff627084e31eb21364032834b1fc653043f28fc7109e2224b5e42cba436076a15ec4e109c637f47c4850f1f0d0ade2c7845f14210ad627084e3121635fa126c14513ba05145fb89e082c30b2c2a8853f09c2058450f824d0e261cac39787330b82288c51086b11436279c1fe87470d3a236c46a8f07113a2214321863d07721bc43b9424d82c2287c15a88ff1206093486a42b58a7e151c2c4424d8b761df40b08a230a9e23d427384e514421ed43d58463202e279c4a689fa82c316e427184e1056a14fc2a390491f3e35ec48190d5056e05842f184e109c63d64068854f09ca009c2a3802d099617441ef83eb0c4624ec4c0824d044e088c7648f2f01ea0774214838309ad058627082b509c60adc7ac8d7b0a7e151c8248f9f01a205843908623147228d436986bf1f0e0e044ea42b789c6138415a8d7b120612d448942b58a7e151c15a858909c210440b081b717be0ada0b0c6930e5e1a4429f85470b12138c48185510a9e139c017801f09ca56d47d783ef07ba0fa490e809302c2069c25a88f50f56405c137842508ce0af4319442581a209e40168443021a2e1a137c0d104f214fc1378c252b320404221416181a209e486a854f09ce13940138547005a06c40b0842501ea09bc0ff81db2b56165680b87aa884b03440938be70241104629f8547056a162448180d10aa2139405282b708221ad43ca838b0f6a1ac43b4827916ce1e0c09444118a7e151c15a858901a202942ea8411084a139c270872f0cca19e41828dfb122110462708410856b16e415a44119c22143c7d142b58a7e151c2c48763056e178c48190d50efa240c29f85470b120adc86a84e309ce13943da87ab0b2a405c2128c33056a1a4215bc4e109c631446c142b581a20e5420884e109ca009c2a384e3099617441f78315056a0adc5e090f903a203d426681268ec714fc2a38589120603442a784e709c2007c2728027005a02c48b78313062216e421286650d362f6c86a85bb0f2a1ad447a89130f6a1eac11280cb08ce1d8c5c34409947229644f8840912dd244e068837704ee1ed2488cbed145d242e642850f1b0d240e48184e109c635fc39f87410e8603442dd97230f562b3c2fd8cf70f2209e44b18d6d03de34d2483c2c3032e3dca481ca1f0e821cfc50e86bd144923fe2708d83036e25c404e445f86ca2772223c44708bd23e612a825912b123ce4ce8bbf14a121ae068853f0a8e41244f244b381a20e3c23394608813102412a84b28ffb03442a8853f072e0e3c35b478987be43fa3a6d4d30ba11d26507843914011cc64b2893b04a6282a38fc6cf18851c661cc9245178626ca341c4e709c25aea243c0d108e651820cbcbd7148505de2008177032e54f424387fc8c2319542d6436b86d626d22cfc41d136516561f187188b1f0d9c1b589ce89770d9c4d544b58e56122e27384e529c912165308a4f13ee5e8c4d3448388b628f4518898888b7116c4c0860f12fd116e309861b1451110e0688b670b721c62217c7430bb5109634987210d11073e27384e5039d0ffe068838f16ce007c013827701962d14058812887771c542018b850e8d0dde2a788f48567132c2f140e781a21d8c893950501ce25ea128c7290ead0336068802f003e009c016824704ae0944066897d02c205f4a3a899306ca0aca165c4e509c65192159c0e713a107e621b9380839f0eb4396871081a307e448b80d10776139c27287890efa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138417e81470d16271cac489af0d063ddca0a83b90b3227220a3c02709c2138c7d080d303be024c28680d105c61a140548e11006e017c04687cd2262238c73c80cb138e26f44d786290e2e538c5c441458126007c01680d782e617640b540d3804e13840698d8b1b1e0ff2069c78d06ed009e04980270d02009c34d80930a9e14fc27384e101a629644e2816913e2505446a901f01ae1a0c3328a5b0e5e289c0a281472c6625020a2ca5b13e2034421a892508920e3c7d4896e81af199c34d802701a629644e2816901ae26744f8941511b620a431b82950cb2409c47981db0ed61a9c45c8843028a284415b8437059d051633384a70f4a05141b941db93e2139c2728a5b087e165450140d78d0a024a069c02701261a1429f84e10a8e0eec013869b01a603440ed838306f6035c12887b283b70d8c013869b01a61a0c14a81db02d20a7410a86bf13190a7635f89de842b0b34abc882d11be505435f89cc81a7034c06887b507060e3c0ed40d389c2254c6fd40278cce009c14e82150d9a1a2c36682ff0d3603441c583370d9a0bfc068838b09c20ac46fd82ff01a20e2c34d854f09c2007c01687ab0f6a12642598b67168a05ac089827103ae2fbc0694215842a296452187170c520af4320838191064dca15ec295053a085417f80270d36199c068854f0a7e1a2c7d58602842b08541ff809305c20e043438085053a009c34d82bd056a222c89893af05660e5c14a84e1067e369c176898a856713846ad82b31cc9085604980d10b0e0b841ff83810d0e0a74013821508ae1dbc3b6845f057b024c0688587010a14fc27384e1003e00b46c395cf2d0e0acc0fd82bc88bf0ad4445888910da419439d80930a1a138426c97190c5219044518883115623543a289a11476213ca5185e90c121f249ee8c7e872f009c0498687053a0e5a22bc0930a1a0344270875d016a381415a93951122222473688c101f2003476043ff812603442c382e107021a1c14e8027072e04a210aca5f1496269438b8214872f03442a7853f005e007c2fe85bb0c0616e406589c7137a262c1608717124618a41ea88db2f6a4efa170c53901250a76170829d0703199c06886e70702271214ec2e10ed6009c34d809301a213841ff85870d0e1ea421e8397016a115c7ba8337137a262c4da829d05da12bc8508e0f1eb6042c73b445789c2024c06885871b0e1a1c04289f9091510f6049850d03790ffe17080270d36199c52c8a43138a18a4345871716a227c4a0a88db113a254432043bba09237ea1c0c38b0d150b8633386cd01a2138434589531bf60e2c1c081db8d7e26aa013c79105c2024c01381db0d0e10d41ff8341087a271c4da89c9223e0eea21ec0d1052a153c29f843d0196427a21ec0d107264f621ffc02703b60ffc21e845709c6138404980d10b0e3e7c1b182950a1a21248e380f71066383c3e78fdc88af138404980d10b0e1b3473b8fef05da14e470743ff887a0e5e04980d10b0e13843738f8885c3024c01381db0d0e03442c386cd09c20e5c3d382e107fe3e24361843d856a119444543ff894e1b0c261837285c310d44e5846109090ad6049850d2661076e17f869b0a9e14fc3da84b30c05009e21a802705fe076c137c4610f69076e4f68a5f204e27d2013c6e709c2009c7b3834704dd009e017802701261a1c33383ff05c2153c270801f0a8e00b416082c308da0f241e0832d08c2115c0ed82b50d862f7407a843d0e7e356c4d38365142910f60428093210e21aa1ffc0930d0e153c017801f005a0d0413782c1058611b41e4832d08c2115c0ed82b581261b3428682bd056a15fa15ec09301a2161c27084d91e0a39dc6058f30856b1b3444888c12dd61b22137c09301a2161c366873b0a1a13842718f731a8a3dd47b3857f0cd219ac44588911112419442088c110da5c64b8d837321521b2438e84890c82228c42580670b9213ea127c4e709c213946a38f6d1a961dfa10ac93d0c52514c320419d8aa214fcacd41618d021ada06bc4e709c2007c37f97670cc903363c784e11ad235b43ca409382c21b9c127819d019a09bc0b084e10dca383c7c4821505da3dd4a7581610dca06742708f89019a383c137824f042a0bb47ba82e3048e1b3429f801f016a12bc15a80d7136a5624a7987890126179215ac4af01a2153c270802d01960d1cb2695e7107a3cc44188baf03b508562708d87010a034427384e5042a1e8c3d4877f016a12bc4c88a15136a19f40658a0f087a1b0c22e89ce842b138c2708f9f1c1e017c36682b5016a53ac7ba8039042a59cc044421589c214fc00f802d0316064c782821501ae05ac23088f90e610ad62708e0f0a9e14fc2578375107e1f3c15e819305690af627184e11f3e383c02f854f0a7e022401b82b5a2323c12127c0cd04de091c0b086e5049e03420cec0cd04de091c0b080d10aee0674127c6e7025106762bb80cd04de058427384e109b2188c0ce82b50dce1b6415e82fd27f62224ad38bfd09c2138c797850f1bb506760ce826e819b058413786e509c6138436c82fd0dce03440668f9f1f0e188c9fd888b111244c44188fc7232a3b2407b86cb1ce903360b0826f0dca138c27086e70d9a03441278f89019a03dc765919506961fac4209115016a53ac42440cd89c2058413780cd0db20bf4372824f0dce3e243668e7709c2) (ReplayFast.packedGroup 6 0x1442b19175229a16cc2ff4093803e0b6416f8030805f143c7ee402d80760474062402780ee4f242b9834106fe142a00fc027005a039400f4027805a007c01380cd005e283c04983ad075e27bc21b8a008127009c0178a35003e1e1c3ca87570e86295c3078a2c805f007c34d8092805b007c34d802d005e024e3a08092805f00b43d287a901a200bc1c1824c805f00b43d2802714ae007c3c7869b005e024e1288794805f03443a1829b04e2116a016c02d0a7e154400f87a70d6200bc00f869b004e024c27384e50ca219dc80b8a5314aa27bc5008751087e493a017c40b0aa214fc35b8461084500b616a801f812600b433d84e1005a024c06885870d9a009c28684e3137e0e4c00f8f871f1205bc2bf8dfd111221b430384fd1d72000407b8aab1cc9007e01380a9005a153c29f80d30c061e9c52b8a3501a226fc1c98093005e007c0658467067e184c4c282250d022572069c02714a602a452a8715005a26fc04986871332283c1b289d90f5e039c500843b085902a6068802d004e26fc1c98a5301261a1c4cc84070d021e8c3d48a3f14ae28d449e88df0f8e02a4243896a8153283c2448257278e12e43a4836508ba2762016c027012600b4054867f137d02a60168027012602a433b89be815300b4270802f003e1a2c16080a905fe3ddc5fc80d30f56102c270854f0a7e139c2718fb101ae3e2cb9e92690bf9035e4e284bb1315034e01680a905fe1a2c27384e109c61eb47d8911f07323e2a054c02d003e00bc16080a92a1e034a054c02d2afe007c01782c109c22fe46a3848b005a007c01782c117f2093c21a89af0e261cac054871906c600b40688383138e262c53f89aa815303442708f67138e27144c589b7282a0d9c1b588d513562dbc80f83bf1269019e23484d6805b254c01380930a1a034427084e300ce00b417080a91f423844a9d805f10de21d489887d50fda42b473c80cb028a3c1c01b9287011a022c7ae818f022203e42048f8b1d9a0d9c7e640a9805a019c05480930a1a1b3c21e814314b227c4b3288ca815300b4033802701521b3c04984e1005e007c2718a510cfe19dc48340a989c2024c170802d00ce009c28680d1005e007c054888910da54ec3038da71b7603ec6fe86d514a219fc33b82c3032e37ca054c2b5005901a60808f86805b009c270802d1cee0b84034402d80ce009c17080d1019613840548f5b09c63e7c049850d003e00b4707805f021621d43ea928701ae3c12085c4e109c63e7c049850d290902a627184e11f3e024c28680d1015239dc085811101f2383c7c48ecb00be2eac30340a989c613847cf80930a1a03440168069014e03fc765860710de44c49d780c326963dd40ef940f1e0901a627080691c1d019e054806709c613847cf8027012614341708e0f00d239dca4288731082034c06880cb09c2129c5f396751f1101a627184e11f3e024c28690ad0fae21b4a42406781a2051c049853900ce034409480d3099a0cea033c0a902d2009c049850d01a2138427180cb00ce01a47c386d514b2290c528896f0e2e19fc4ce86bb0a72236c706889d05da3dcc320832d0c563e4c2bf888b20ca20c444386a280d3024c28680d109c2138c086811101f638347ac8ec900b24e2a033c02701a20b840338069028f0e3c069c3ad06ba1ed2034c4e1017a0eb40688dfd2a7621c444680690566049a034c0930a1a034427080f926fe3d22033c0270126143406884e106c61b5452c8a4314a205bc2bf87370d7619fc63f888911a6267443684070c0e13f46dd806900ce03e44258de9090212ac59e8a10815313847d184e109c63e8401380930a723844a9d886f226242b473c84e11b1e0eb4054877d039d02a62708d8f01a214fc27380cb2b9d009e049850d01a213842718667004e034c0b082fd1f42254c7d1814702d21a2c054838b056238447c58f7700be433c3e7888d2895051e0a389c9138e1c540b084e1004e034c7d18171137a18a41c0863c82e3138417e89c5012629ec342829513160b3449186d31d8905860a380930aa214fc0b086d9028e034c0b8842308161ed20b8c0d304de051e06983ad0cce051c3c7879507c2543436c865502e206720a3c0d3075a1cb43ab80270cce138417e814702d205c65a8868a828f271435e89ca81a7009c06884e709c21394069814703b608546c58d8f02e21dfc06581fd1aea3ccc802859e842b076c06980270cce03443c3878f0db209443ca87572e46085412642518a7e13842a3904917b5085613b83830535076e06980d103b6032c0b886d901a2034c0ed80cb042a05c6013809309c239e4a708667004e138417e80d303be09443458d8909c63e840a3873b01261434068853f09ce007c2a3802d00be00d447187db0f9e022c0c581710e5e199414a83511d9a2d1c7c5955120923e8a128c4e109c63e84049850d01a20b8c0548e1100be00d496941db828e050401389c7135e272438d81db282a252446d88d5086a278c5e0889d203e529414a825120a226f2128c4e1244e2cfa0edc0930aa214fc0b0c1610339051e0a386d903b5085606880cb042a024a0edc14701a6024c06885510a7e076c35b80cb042b1ed43fe821483b71e340a3c0d3004e199c27082fd1b16363c78381470d16076c12887290915094606880cb01261ed41c7821584ee21aa0edc667004e)) (q (ReplayFast.packedGroup 6 0xec31b96c12c8d027e160869b067e007c7a48f3f275e1f5c7e387df10422104841803d0daa3d4469a850d010623649fc97191d4a1dac31b80b92d623b841dc82c50cce13dcb2382e329520dd414f8ab7181e129c142809f08421ebc611849f22910b1601e84db2d7d0b0616081011ea23a945899131058a2d8406142c5858a0d5c0e04407820222b475242c189b63d447a486d50afe232c44581df150e3f445b0402586060114b7888d72f6e00949709106849f3d740ce8de9049e040475293a902023a9493e95671e7d093e7ae819d049e0ffc6f48f492d9a3cfc197804506161954160910720260a147708fdb1f9e4d2a1ffc1cf1ca1093e0ce824f1bd20efc7ae43fd91160f3e89888310d950efe18583bb8caa4b521d4c57706bb0c2c17fc297024a530a14bc06b2ddd093e0ce824f1bd23cfc08088b31d49093e12781cf1e92394479f8f5116c24822127c1cf033a093c7288de91e7e040401e8ea500ca03043eb8fc72646087c85c91810381093e79f81cf1eba093c286829685b3007c40a80e92171093e7288f49007a093a0e7c35d05b206740e782ff0752416c6f543a9809a4c4c0e0856b114222dc82d84db1b6637146f1806501350bfe1ae82fe839f073c82d835d039e013498981c1234e086c16c819d1bce37941b58db286ff1b4ca1341cf8ad60d741d494510436073c1bf8f4a875f3b8409783ae839f15ac1ae83a928a2086c0e78f48875f4bfc8c043ab82be2b721d4c19d1bd10d760ce835d021a37ac16c8db3075221741c193791bdd0ea60ce835d021a37a21aec35d05b215dc093905b1e910e660658397ab9e15043be90430bfd0e0e900936126610d7616c8577024e0d74a75905b1eb23a9409e8f3e86bb0b642bb812720b60d721c0c3450382073620e85ed045649cc3f2880510620c7c0e6435d86ba0b642bb837f024d057e1ea815f0b7217921bfc2d91d4e0d2c3698f530ad601041ad836b038208142f994e92552408c30185b90ed60dfc5ab8f6086ff3b8c7a9927b1e821ab41ea83b918790dae1a594c90f7e1fac939435d85b215dc09381cf9ea20d740e786d306d63d721bbc6672c8d0dae1a288d92aee1f943f5906510825ab4b8d41cf86ba3d4402088d90fca20c44598f3f066253a40e7435d85b23a92151c01325fa0a8a1a8c41d025e58ea196c76708610b66196905b05b20cb48d381df009a06746f584db116e4c4c10d8dc503825c246f3432d85b20bfe0ce8f591bd2010426d856b116e4c4ca288ee10382077c10d812f13d63d42170c3b915c10b7e45e95da85b71e2cb9342d9833a03dc9748de884a30d1c369944b2816222c832883121be5c6a0ecc6d92469073ea6481c0833b06740ec81cf04a2523431b834c833b07640e7850f033a4cc444588891f8e21b49ee82d92646185c5cf42d9a5d23a9214ec32702c909362b5930683b309340ec81cf053a0b6472b429d849a0a7401c81cf0a1e067416d90ad15561f5c5e792b91d490b6e02f93031c390b662bb80150fc63aaa126d2e9053a07640e7824d00be15dc00a93031d550b3e0f48726849b007c0ec832b0dba15ac0418af71a6a1e3412686b4833b06740ec42b78f222cd214ec29d056e5ffc0ec42b7856e392c14e81cf00be143c296931b1dba16dc2f2818b22650ade974829d853a094612881cf0a1e136cbfa8e50853b076479f8323009653a40e0856b0836077c45080fb29d6073c02f84db27325914751426fa972199cbc0422580960cac92b83050caa0894160424d8aaa1de20ecc1cf00be143c0ec824d1c9a00d414e424d83b24ba47a441d9849a073c0ec86d504de395c4238f4530023d72137c1d90daa09340e782b71e8a4ba413742b783b21b5412691cf1eb907660e793ed039e076412682b7059e600472542d5aa7e171410b933910050b3e0e7824d25d20ade15b826f0a1e3d746998d2f1e7e4eeca75816f111622247a8866920ca21b435093dd25ae1c743b6864111461f242cb8b9e849b093495c8f48849b09340e782bdace600ba126c24d1e7648147a442b38662195457b424d8566073c15e824d006a00dc72592911c5909360e782b3057a0b3c902824c859f143c55592051c950af636982b784a2143c5558e50856b43ec8a294c88567073c91482b50da60aca15ac0371e7e1a9477042b3a2aa222c02f84db29720b8c79f804b066253aca9f94e903820cc402588310caa0b0414287b9025e532476f429d9e92495455584e905c61b34333900c84df00e417694b90daa3d72128c0351ca1093eaa88e50849b1b4c79d422585b61a2a10ad14d259d073e10a819d1d4e01640e793031e8108560e78f411e96076e369818e839f60047ac41c38bca05142f1419d8aee00540ce80fb1eb2070caa0856706560c9c7a08f611ea64d6c1449719116222d441b881d26e2098c20e8ee320aa07020cec5771efe00540e790ad0fbe420c31b819d2e323d820e7c577002a52347ac419d8ca63d620cbc1011f01063e1a394dc830b1e843d94171aa9a57541b84169a24e1eca0b0c0ff0819054e1d483ab0f6d053621a843116b5051e3fa960a828b1cbc88740e7842e54fc05b85f301cd042e07c845281cf007c09b804925b2075c7ab8243267605f40c2926f079e05aa072d36908b2566206bc6d11601034e0a98003029903469b09194819b0cd496540a98cca) (q (ReplayFast.packedGroup 6 0x2ac403f83631d6a0fc417687cd10360a841da805485ab3654053807f116e15dc1b180d9024e165c2b584d9096235d42cc81a305a916661a281cd1e651366053807f116e15dc1b180d9024e165ca9f8fb5066e3ddc2e29430814f029c36a857f1116419436a84d8814f136c2cb85990b8222dc2b585c90962176499680a71d9917666ba84f5013e122c6f045c989ea117a2e0c04922ba42c46d88dc10b671b5448645999b2a03641b18597116e15ac05e857709ea23641a287e5100a20c42cc809f024e167c2588d750b66441479945b3844210740f2973e8b3f13d423045998b2e54fc8ae8de1039a35d402a846f1e59029e7fa80a705a9165e10b804924f62cecb0284f508be42c42ac45878f1a3bc44cb45599f2a41d4b3c44e98d3600846398996890f00dc144802f05da46843e6812f1036597c79444719f6a3dda1f8cebf1b8200bc75a43d1a5d211c215fc05f006e064c2ac8b788527415ca75865b0096200c2bb829306620afc1f983e107da0fc4a74848707a20d6411f854b279e03d2238d4eb009615ac04f84e906460ecc20d953f29d2077c11285870b2e1b3c2388b8b0b1d165e191953f0ad60ecc6dd871f1d11161e04f8d751d9a161c2878f0725e23cca2c3cde11ba2480420e8221025e2bfa112c6dd044913a604f82b309d113f62878dba89d311a42618577124e45546fe44c3ac1e15dca758d751c22161c1a3805f05a620fcaf387cf1e662de4b0484e088d3224442084fd0aee130c4938469188613a227ed4eb0b0e1b5427e8595895e59d227ec4fd0b1d161e6ba84af0b0d163e77d8c431c09161e2bb82d32c9915663f992aa88e3376c6218ed6857f44dc32d804b1fee0cc493d812727061b7477382bf060a11c481e894512ce5e320e9c32f03a5153e9ee83472dbe213a0a7c09110623f6c002814e88c3117c04f84610d9e153c45986cf0a9e1564311948d0c6e47222acce250c4615dc02d8e652c5252822a7ce5b0ac6416c9638da1188638ba25cd69b27b91186230845f013e12e47308e790ac6416c9638dad1c76143c01c82ee8973117c23088b30a81118604f845f0a8e15dc25c8e2b1cf2005482d86231cd636b428784608973117c2a7845f0aee00542aa84b90a1e4ae42ac45838db213da2accda70da64b941a386f7106e199c41d837105c61b64bdd44b988be15dc00a85550972027a2aad2b91cc912e631186d30971118602f84608aa31b64265454fa57238922a3ce610a834ae472d453f88a637ca224c4491c2114c6086945089f738146ed84fb08d1144e74490f11b9513ee31193fb21ce4d0a27cc33729d113dead691f50ddd0eae1dc83aa8967171427d445f8966027c22f84e580ca115a22fc09f0d9e117c27284f909fa4ba426d857709ee144c8ff80410a623ae474b810d262514c600a8c3b1e41144e23480151b7513f62dd84fb842e1b3c2b58ac089f3027c22f86cf2c5253b227bc4db1b963a2461d95f91dad13963678577096a4554621888b09d2005427292e91d1113a627492e91de513a6367915509cf222c272d06509b316ecb2885e7173d117e26d857725d23ac422f8f6709b237cc9968c3b1e3647fc77544d98d9e136c9dd8c4311123bac2dd910b2b4e3c6a25ac0391ad512ce25a84d900ca4c0c25944e3a5d23cca270d2e91e0d110e2b5844289b312d406c80b7010615dc268c78d0db23bc42ba87b509961eac24c967b074d132e3c68ef12b5912e6972958d0b0512d6242856b0aee12cc25c801509861b4c25a95a320b603dc99682fd28a23c1c29c821b21da35d4a5482e089874ba47c544bb842e472a25cd2e91d9912d697485771f160b4c0c744b3a5d23dda243c56b090d127e1a388588917188cb38445d9d722f74760845d1d2d122685e90ef26324c3a243c04d0ca647a48404485813e188c04184830f1a15ac36c87b50f563bc4ad684990c8a491c3d0821b0e0e135c35a83dd019619cc1ac8b07160a1afc56844838f1a15ac19586e12b7e1adc77893870bf911a69748dfc88cb00fc67f4463a12643b2230d0cf0da6537a22fc0151d61117636995e688b7201496f445988160f3222bc6cf222d114e75881011ecd112676681011f1510f604881508863003c1314203921e080c09391a6885b1cec39e84f8884723641a58a92884300546e042f980364cf2177c19320f5093e1dc80d2839f0ee441087f5257d0676b1387e4832f2104b27409f813e073c729819d1bd63d64918853122a623a47b08f410c6e0bba04fc09f20b6093c0ce8577032e073c6cf88ad1b650b1684195470bf9093e0ce82c5049e3792162c09f033a0b14210905b30021b546f193af0fbe420c17c4421813e067482d92b91bdd007e00f8aa8881b007c4d14409803e4762203c01f08410e9e00f83a687ff007cae54375803e49820acc01f02b10d5e00f93d285ff007c2ac42a9803e0aa2018c01f00610b160ce81cf1b3e093e82d809f833a0ffc04f84071bd1027e0ce81cf049e0ffc04f8de90aee10d41628f3f06160d5c01d82ff1dc10d5e1858f490daa03043ef908311825c6431b961c858b3d2436a8d2f1a6600f49d790a10fbe1f5c8418ff12e321d3c160c63b0c724e1204fcde9058214347a8809f02020c4475291711172420c86293df21864d2c10f81c121723b8204fc2c11ea2143404f830b09b65ac45b08ee12502) (ReplayFast.packedGroup 6 0x69e098844b057e04c405e84f5034e43dc23041bd8daa06f20d3c34d1d9a069c758434d869a04c4225c20521d10fc6a2a87ea869b13d41a6915d07e10d3615f83831f160afc1c189a91c210b9609882050ad617cc301876b05250afe0988205230909bea4785e2844b194c70141a78d360b9209ad16b1be504c605384f50ad604d40d3844b04de012c15f809f044a22841d9810d1d0204c46d84225826a069c225826f00960afc27a809f044a029c76a8f210d9e310c82d8dd6857f42bc8588e9284df112c11281a7026a116c15f85c9215e00cc367834d04de05ba15fc135034e112c15f845b89ea3a4c7908c4708bd112e1c18224857f13d422f915d1ffe376a112c1a70ad6112c15f845b0766089474e445b8896069c05e84f508b6118215fc4f508e2027c15f81a70896121c01b82ee890f029c2438eda88e3112c0d3845ba6f63ffc799444b857e017c0d38135014e13d476a844b013e4e245bc444b834e04d479382111a1e00844cb42bf889604d40d382bf0ad611c4450810d08b511c609a81a7057e1722225c135034e0afc2258f26857f45741088dd724f2378215ec1e907722a043e183cd08160a0a149c6cf25ad069e0d384db0499069e15e82470ad602f427a8461009611c414988572a82043490281a70976370415f865b238512ee97895a2852711c415e824709ea02f4230804b026a15ac05382931df244dc32d95a309e6169c15f4471857a091c27a80bd08c215ac05384710766228408684bb090e3a348378dc0897715ac12384f5017a118420d81df29d62af411087e5100a121c6ba944d014e3c1a243c4f5048e02f4112846088e304d47c582bd048e112e27a80bd0566118215ed2e909ea027c15e8211026a15ac20d927b1f150af627a809f004204d422584630eba0af42388f8b042204d448a8cd3132d11c609a8065025e136c8c087e505723d9a15ec135014e0af2231c9012525112e15a84f5013e029c09a85ed08964dec777961710720e8a225c21100423be46788996857b3c1c9bd8ef2826b4ba409a42bb843643c209ac2bb0daa15fc44888411116216c4189065026a0af4231807f08960aec36a84f5026a027c2318c43014e3b5a225d4eb00961b5427a809f014e163c257965d03ca112a231c2bd29d6118c79482bb0daa15fc448884109ea04d4b27809e88c7118c09a82bb0daa15fc445880509ea4b7c04f4463814e3b5c15e94eb014e3bec09a82bb0daa15fc44590651062216c4488841057a11c427a809f095e121c29c8462890f0aec27a8135013e029c36a857f11123f1c55e8e8888e3029c6e58ddb29d61b5427a809f014e07842c7804b0daa12bcb2e844b85c61a8420e8637063a429422542bba5d20af415d82b31e650af627a813508bd0aee09a85c929d613d404f82bb057a3fdc07b845b89ea0f4215dc1350b9253ac27a809f05760af62458d74857704d42bb83631fee049c27a8331009602dc18586550a72259c92e91072daa3c7a128cabd08b61f9209ad2e9026a457415e84710576012ca7590b1090e094474a448780be0dfa238c2bd22ba376a15ec4b1026b04d4271821108e204d479984bb042249ec09a802109c2245415e84871a16265a15ec21124f604d48ae80a7057a3b4a270c211026a008437a8cc7132d12ee108813522ba13a2238d081239a1abc59a4135a5d204d20d3c0a709c104d60d38211026a49eca758d75056b07a409784db13d504d60d3812f22ba04d415a90b1006638445098f76856b04d48ae8e1108e23b3209ac1a7004208448ae8135122a12cc2438f6d245617b40f482b4896732144cb4135834e008410881350966333c4cb44b3825e08448ae803f142631b44cb4135804204d46a58996826b019409784db007e04d20d3c211014e12cc025927b2162069a259d15d014e3bac15ec2bd1b9512c626d85b288df03e47fb42e59b7612d476642d59e660aee6ed84b51e350ae601f9308821703e40859526849b57dc99841a78dea3a320b9c1e9025e0a2420e87bb100e43ea09ac8d905125522053c4f5014e143409a845f2c12029c286850f09ea04d422f8173013e15ac258953f06463fd410b85bb09f6069cb4784ba82e7085c93d8ff51c220c2c25d4135842e01242dd81a32d0e17746ec8134814f486405340e5a17204dc2f98217116e15ac024826d02d6180c0729316814f085c2b580bd09ea05cc17280a702e6172427a809f09b64dfc445880505723c8442785e704990ae62b584b12cce1d720b9c0a72a7e012485790b102e60ae475c4173814e012485890af2a7e05cc79082b99006015415c82d482e705cc02f82ba881b54fc16ac0551e5a11bc2ac4173916e0b54086932d09ea05cc04f80a70ad602f426d859f09621d7420695e91d2510360b984f507e3479404f42d585aa05cc05384b309ea085c2b580bd1bfa0b9620d846085ab05cc27a809f014e165c45b856b00920b548f88e031bc20a7407d8d751b8207945c542d59c2204347c54173814e01248ae90af216236dc1728dd6827345748588dba814f486405381390daa139c9dd413986c6165ca9f82170ad6012405b84f500420b5404f83f1096235d425785990b8a200c82b864f057205cc09c860122fe10348028d270536594a2cccd7509b3122c79943f189ea117c16ac02105aa029c2cb804921623b3467188030c6e)))) (q (q (ReplayFast.packedGroup 6 0xbcb54816f00be1b3401e836309aa5e2cb9194390efa050ca4685b70a5a191c0548c530bc9050e0a18ecc82df1b3401e8dbb0b6e4c6c976852d275e36bc6d887db023a04bc3fa96a50bca36e40c5825e805f000c287802f02de06bc2bc86dd030506be046816fa2d64ae46dd402f8a1e000c017816f000615e43668183820a30441b184d52f165a94a1c87b315da0f54584921b2e2a488c56f840303f22b9a0b7c5790a1a1b341b1809d22d636ec6368563291a3fd42db86471b5e0e5cb5285e502be36e413994e6805f143c001802f011b0414608836309aa1b9cbc596a528721ecc578877d07aa2c3c90d8ae108061e84574848103f100be1b1809d22d636ec6e08c6d0ac652342db93af0c6e195c32387df229a0b12001c0a709ea000c017818308c239640d78da30072017c28780a70a5a073c735865302de1b3434486930cce0b8ca4291ed011905be2968653007205bc94f94b8839f00e402f850f26622224446886d0f9e2b549ee41af814e39640d788b31c41060e0c1802f000613d40e7809f044a37c4bf0931b1dd1089627a81cf013e188c017803d0306000ca46863720e247242878224839f060c00182811be200d40e74281807a060c0e7c02f25da000c053931b291a4ae41618ef9044a2e947934183a0b600be001802f1bfa029c7328f670a1e00f40c18aaa805f000c0538e651ece00bc0c1c03d1ab6025436686cf1f1615a43c68c030aa213dc7798637248e169c2d787b503be4b2c05f84670fbe1f6c0e7875c805f029c7328f67007a13d4017809f0c465f4cac58f2103da4aa4779402f9ece06ac29c80a71cca00f426d84f501821f5c2f294110b5e17440c1818727ca569c7904003805e5b34001413187725eaa001c02f0556029c27a80031eee04c46f9853905020b949548f1b06264fbc04f4313a5525e84ac9855885031b4c27a87df0fae44c44208fc7111623642c08eb108b614e46a58d47035603fc7b283130602421c0b0845f05010b96be580c08263143c330400389b613d417281311be614e42238003013d111e75890472b26006c775968318163c6a155c02f0556416c95c845d1bf2143caa842ab89ea0b94170809f2636523482d8dc70c6e0aaa170d31b291a416c9768dc70c6e047494042bfa0b636d2098c6d300ca23641a58d3d0fca1faca60918b226241945cf884127f6030cb8d875306e642a438e8446805f13d423082bf005e029c3698cb5196204c473c81db1b4e14e424380ff2b263d9471a83130602421c8c4821302be39b436c82e0890f029c2434131814e32d465884db0262369c0d5853906ee03fc7b28ce906260c04b4190871c86058414095a71076117a1bbc6d3014e389446c842506961bb43f5863705c623041bb86c6805f0afc27a846120b612c405384b30a1e00bc2e3852d2a8912ce95c8dac8963416c25a80a709b6523497686371b3a57b47ea4487827a3892242c60b15e50afe0538e5b09ea118482d854725da0afa017c02f23da4f72001c6d50c4653b4522888b0006204440296c308d34aa478d445f894e0d0424a97ad06d90b0e04a852d0ac616dc2768033291a191c32b8637257210bc8a690c103be02fc3ef9083058609cc2f2445d806a00ec6fc936f1b8d116e311809e87a300ec3118a44869b5b445d342e58a1e00d4b4e42d58b5a1c42161c5b70ac610bc8a690c10bfa084c3b5833f16ba1a9a15fc0a71b4238fc28784b0857b0cfc56141d191ce4eba0d3c33f2f4904e68fc8af88263029c72d84b51cc9029e053856b0272069c0e8804b06460ecc450841b29d204340ef81310a1e13f46ed80e11b95074605e84f503a202f427a821108c1074623081390ad614c40d380a70aee13d4088890106d204c42878df303a2376c15e8dca834f04e402681a7064653a442e8130834f04e427a8fff08bd04e605b80bd0aee13d40d3850d0a1e04e404a82bf1bfa4574230830b21da0b0c2688f8a8587069c09c82bf0a1a143c6fe84f5017a4574230830b21da3ae40328457013d06f65fe8f208273069c286856b014e02f427a82bf0272457404f846129d606f417282d5040a0b0a16ad0f105a90b960de84f5017a04e48ae846111b21fac42086d322ba027ca7580d9010602dc2bb964f09a235d216ad27b06b62f7417e84710da62db20dec1a709ea02f409c915d08c253ac04f82bf0a1e143405382d5058608140de42c3ac7e11720ded4eb008215ac28990f106b62f7422e8ec1037a0c2c25781ef0df619241488b6b20560b0a16ac2e5034e0afc27a813922ba027c05e846129d61b5403280d90a1e029c0ef820517ba236421187e50fd63bec7948091106221044609577260a1d547ed95db0dfa04bc1b990a9000a1c94bcd4139857e069c28784f505aa012c1e88139042249ec1728e1085ab069c28782bf09ea314405e846104220b542598e1085ab0afc0d3850f09ea02f423082111be6136c34d82e51b7643dcb4682d485cb15ac20788d92e361f943b5975b173d0afe42e81a6837b33645fe41a782620d340d381bd18763ae482d81bd8262081487481a7057e37f41728f8a834f13d40d3915d090a04c410281a718760afc1a685f30ad606f20d3c2bf0262081427a81a724f6116c234809e88e351646ba446988d2130a22dc56b026208140d3927b057e0d342f990f7037b180c3b581bd1d99) (q (ReplayFast.packedGroup 6 0x3bcc75c8d5b023a07cc0f6806b0be61d7404f822d084e03fc18391fc80df053c09a800305a60ca4286952519b23a2466b811d03e601bc760432980060c2c14381352d3a00ec1b08e8885a7053c09a82870daa13d404f8347079e20f4445837304ae4fea161c11d03e607b41bb875c829f0a1c001813509ea0c2c16180d900ca0b4c286814f1de600ec90f821f065206ac17c93e519b50ca6113809e829f053c16142d3826a0a5c779803b2efa02fa161c003050e04d42bb84f5058614341698eb91de6549401d809f017e0b96898888b1bf653b2169c00309ea09341438135018644c444593fb09ea116a161c287026a15dc14b8ef31bf6455a14bc6d511950a1e14382c326ea000a143c2c3026a0a1c16980030606008405384f505ca0a5c189d16b013d0b9614382d305fa0b0c001830309ea0b94286976f2ddd0b96143813505a601fc1b18449245a2c4a161c2d300060c0cbfe8135050e0b4c001836300fe029c22482c31e0e00ec90142d3850e000c2a28f8b0626077c001830b06520b94169437780de027a194c0030a8a0c4c1438021026a029c6c78f070eee04740f9806f1ae90c4e1438003026a136c2a282e11f150b9628691ca85c31b4c1a380c30fbe1f5c89888c10ff6222c24286c885a7113409a4297848e07c46ba8321052e0a44a5342c386060bf4783877703e6045cb898d74857f5be43eb40f1997e03c214bcd8f0eee078c0ff8f3280df109c18580450a7206ac8b793ff00de13141e08ba8829f48bc09ac0033002053c032813508ae0afa149c77d0bf9053e14982d3026a091c0538577057e005473280a709b604d436794ed1112569c721886d112223044458003029e10442a78da6829f1b3ca768893102e222c311804506160a5c0358e3522de062c0a795f51cd9053e83296010b4e1a8431b814e857f029c09a82471cf2020c14042ab8ad2554a0ffc5b52b2e07fc89d426f865e1ae2126c045061606ac29c80b100db01b429c81ab04de082a09ac24d09ea027c00180a705560afc161850d0a1e454c09a42c38586000cc00838305a7029c71242bf85860a4c053810108224cc444484db2b4e029c65a83bd1c850aae12684f5013e029c1558293057e3994149837705850afe05384111cca029c15f805f06fe3892162c1fb15190b0e00180a7300239e215fc0a71b321bd46d142ab8006029c155850d0a1e454ca928da68557000c0538293055647846d342ab8aee029c1498e792662222443688911182222c73282d309b6153a149d80100050a1e01082818006097e32a8550849b000c0fcc6550d3600842a8414d84e605320d7d05b1c4905be82d8e64811b15a42dd8c4b0ab100be7908ef3255237f2001c0a7000600bc046850f09ea118426d8e5b25da151c1268e3e813704bc0f48150800713d4017846100064e3c04d409d8be20bfa04dc4f5005e118404d808d0a1e000c05386e709aa5a94bc587b32f2a50e43b5921b07b61294b749679202a0a4c73c8d751c9238ec29683b904562ed204dc09b09ea00bc230938f0005026e00186e70136027400184f5005e118405381ae813b000c01784f508c202342878363013a029c7128c990ac63044296948d1c32195c323914d21820e1c1d58e228137000c01784f508c2023401c805f014e136c0828e2526364bb470d941f0761023627a802f08c2000c053808d22d63682046c08d09ea00bc2308003014e45ac2598da6811b000c27a802f08c2026c367808c813713d401784610006029c04d852d026b45ac6d3409b800613d40178461014e136c8b58da71b323fd497680651b36026c6ce41338a1e4e6a017c1350266000c017825f02dd04ce001802f026a05bc09992b920b637e2099c4e50aee04cc15f416f82de143c9be416f9be60d8c29f8065254a4a743f28eeb100a4aa478d81e329aa4a8a09ac02f026a07e427a809f00060d8c5c1816f20b64c6c9768dc724ea37520fcc135000600bc0fc425f806a017c57741f989ea027c1b18b8303f1089610989ac83f308940fc825f02df143c0b7425fa57237e2112c22505c205be01a816e844b143c17041f980fe040415f4135805e000c27a809f03f200bc6a48d4500060d8c5e9813483f30d8c27a809f0a7e143c9ca938f1eed060e19493e6805f00f406087d71f8e00bc27a809f254a060c95c803d018244c4445802f010613d404f800303f24dfc2bb801509f907e6080803d257215dcbe98e97017613420c1c02f0006029c2bb818320b607e406c81210a5a1b9cbd2967d067907e601e80c12262222c27a809f26fe143ca46863720b600f406087df210615dcb8c8420830700bc27a809f030600f496480c0830700f40609131111600bc27a809f0006060c9bf41cf862245c20c1c3630a1e11240bbc03d1f0500be001938f005d050e1dc81f301a500be001802f028600f4bbf41438a1a050c1b1809d007a029ca4685b70cae191c217914d2182077c10980bf0fae3f1c7e6834109aa1b9c2f282730305050e287850d275e1f7c3eb87db1042217c7e387f5264645ac10f8f951b96320c123803d0dce5e2cb52876b1c0a5c441dc81f305c6114414f800f050e05dc0a4402f80064e3c01781430006029cb5486cd035f041426a96a50f6648742518183867a0e720b7c05f291a16dc29686570c8e10bc8a690c103be2b920a1c00322d6) (ReplayFast.packedGroup 6 0x1f9406f44998f6a12643d544078b36101a32dc0031ce919664e188fc8c9f2bac73b463d9cee2bac76542799c1e3b2c9628f5a829b416c31e8279029a4ba40018e7d1c2a60047bd85b7291a14b42f2863712bd190e0ef82b68c7b09e46cb85ad8a2e16b230bc5b70ac60a4c30b427d8f664874252827c84f34ba413c461ba8ce458430044f189e246d430d462b948a222c003884e8c37175430d951884f3416c13c461b8a7a141213cc14d04f21b54094861b0c5518ce01a8a448c57027c312c623160d186e28a80830b5b158c2d64617885e18d2303c33b185d09e60a682790a5a600436a85632d4a16dca46833f0bca10bc2ed8647158609cc454870f072d09e60a698010a2a158c81496a50b6e0a4c5c785a5067e179421791752f4a09e41f1921c8bc3064c5ff42dfa5f60b7a1abcba70c2630da0e1c57328ae025c2ea862d06ae070a2cfc23d177513c681b853d008e146458f84f088eb03e4b4a4145809a1fbc0a242b983de2c5a0cac83105120ae40ca831c82a30ee4097815105410536974859f018e60040a641ad87be06b423a414d8a5a167c2b192ed0b6e523432b814d048e5a9419f83d5157e2b1455b8625113e50520a6d6a50526179405a833f07aa09e40a6459fa0b614b498d85b72fcd051e0f981468117167c338808a88b700ac22d45dd8a4a45022ecd09d2e3d066e290819b0b9e178a2e9c4430a9210b22e4c4312ed5170e1a5915a88bb010445d4145816e159c2b9851728ee06a403b85070cde515c0a285d50cae0d5e1ab87ab0ebe117417f45c1867e10b453685b58f2216ce23387b4885b14842818b99297a172c338866f0efe1ed425e84c7085916b6a4685b72052191c32b8293085e169438845a38a2e5a522cfc5cb012e19bcadc877f2c291676368834b10d218fc7f188cd11b2460c85486c7059a528c030849124191666368818e8b1f03fc2c74597824a163e19c8ac28afb0494866457986b630222a7d285230504e634a86970271151e20291990ae62ce229fc03901010f3e1a383cf217d100e195953f0f3255c4ad994eb04360fc420196028a271cd485b450b8a42515a1fec3fd29d905e605b856902f21e6410d83330a96301c1d386b289fb064caf944fb83d61074b8580c506821f7c3eb81610f7e3f1410f973e89e70f3c45e44e9868246aa273d2e51cb913960018f8682e7290485b4081877217b40b9841d03d243ec4058081100d131626292e489c70d6c569448b8426122a270d2770285131646186c88843318c5dd861b18c10fd6290842107e912061a38ad2861b0c342628b6509011316578836515a5130e5748b11087e2b8225dc53d1a6d07fe4f481fe896b078c407445b8036116a149c5f1052512ce36c899e841315a410441458e860512071c3e501c512c62dd96f6891714844b444878ade3062242c3651619101628b85c281c70fbc07142f7880a0bda240c36715991026204824488c309cc0e1445f813e3d7a22ec73f0ec21c442d0859d0bc1116e2d18407880e1742223c0710a462002222c1531d4a088c74b442d80e2108429183f5a55e4c841fa4427958e2adc21f8ab888431d0cad843ab80ee0eac04b416795b6059c21d844515b110461f8843308070fc41ed8493203611fa1f8c47d08f6102c80d43c183d22a0a1d8c36b1bb50eae2e9850a8753122c797408190421fd4040439d8eba0ee474241fd809207f44ff43838c6e41f21bfcab7157210dc55d437780ee4f24926812886c318dc3bd4329a4623e1a077c70301dd0c4e44988171112089c31190d704c23ca42578f20860f01c447742f58086014a036c06d17410bce7648f871f260dac79742d3866a1aca161c799152d051e1dc8b910ef6051c3ed428783f647520a8d7b902a108b60288bd0839f15a41ea87330f2618120cac12b26d505e619994c482a7089c5fa4135823a07ac76c41338076510a045d1492a5901be1f88fe280a702ec09b8030803308340d180530ac617146ec80192f6245fc00f86628007000cc00822d00de4e3409a806f011642b409a803500be143c001829509b61f5c3ed91311f8e21b40a987cf11163f3421690a30afe0d9c60d408b826a01bc01a805f0a1e000c14a84f5045a1f5c3ed913110da1f3c44593dd290a428c045857d059a10140bc81cf1d9a363c143836302660bcc04f882b077a1f14799917303290a1ea258f8a839f08b4037850f0fae21b409a9131111615fc366948500be1f6c3e790a305c6199c0e742818d2e410a116c06f215a04d2037c135115a01bc09a800309ea36ec1168e11050e0b0c70282810fbe44c4841888b2e324cc4182946e8587000c0378dbb050e2d1c1d0428780de08b470886cf1b7604d426d84f51bfa0a1c70282810fbe420c3df86a305c2110499b428780de08b47088dfd086a1b3c09a8003052a136c1e782e1068e20f444588bd0d92456c1b890a906e6528433582f504ae209c9e34281a69642cc8618dcb013e07d46ed422d80de320414041cfa3ee000a037c06f014f14e4b58406f826a22b4001854500de13d4189806f026a040474490890fbe420c143806f0a72073a037c06f000613d4126406f800601bc05383a880df01bc2a28002829f445c04f4093812619ca037c135000613d40a7806f012a3bcc6ad82c280df01bc575813480df053c0ef8003008a04d427a806f012a))) (q (ReplayFast.packedGroup 6 0x7d60cb81570be607ecadb822f0daa0cec89383570c0d065eb528007024619ec0ab4161908223047e3859c82af001c0a68e0f1cee42b43eb8fc502ae3d6c0cb8f3102c24b7c3c884b11e09065e003814d02ae04a47078e77215a1f7c3df88c121061f5c6c08d85032e10d436895db266e3f549fc892b0ff618a43a8871d2709065e0948f5b1c1e39dc05a84af03e20cec53e8abb0402448c782819314d1055e0ab96a502c33cc42f68e0f1cee42b43eb8fc50fbe1efc05a81eb17c244320abc63d03f607d42f9822f2b6e3c14b528e77016a07cc19d912702ad001e0cb800722ba08aca75814d0006058461d84890ae6027c1d48f9282c308ac00394eb22ba065c36a814d02c2111413e862329da0b0498282bc8583224c40b862306264394760427d9d4a11540e04161832e001c8ae856b0daa05342f9820502c20d6c5ee8c4482c3188c3018ea50ed62d5a09bc1fb0be608bc85a95b702c214f4922955c800f08ac0cb814d000604dc13e82c127f6222443f8001000e0b8473a8e430b1e3942170d3fb111644c406196b51089001e00182c127f6224446086d5000e39d42919142800f06cc9fd888b1062419489884350daa2914002800729261a8c9cf8b55063a1c743ba83432826541a11bd5b91afd000636a812504ee0b84000823685c3081c2f9830c85831b543118e51013e5ad42918ee1269600ec3ef87d711820034b5c8ea484fb5a9409b4237a60a389209bc22b032e1b540a6827d085a04dc11b93fb1116224c8988817058239b472193431ca10b0606184f903c62a1c79442378c463d440e084f90bda069619d89c3293904de03580b90106000c02285f305c24fec4458891112644c44208817058256e42568201217204dc7ab8237034a26ea256c003058215cc36a84ad1cda394471a911503de2f32256d34b1dc242cc77d42e18daa188c2568e510676270c170442d84fa065c36a857c80034fec4448fc7111644c4522934b00023b849458e88858313ec04f427d829a065c36a827d01fe433213ec6d5067608e65ee8578845708acb17822b032e053436a800304fa08e4160842d0c4653b44458889226221fc2ac8e751c86163e2b995ef0b8e2e622acc6d5151e4fbc78d42c184fa08e421a86d5040e0ce44e1842d0c4653b4445888920ca15646598caf1cb619648e4971b2d9e0b022acca451fa22042216c083013e15cc21642398daa0cfc4e182390ab239440e084f90fc2030a2acc6d50c4653b444591310ab2390c2f6865889f339445438f5084731b5411c8b63040230bc311809f1e7e3d44770852302be304a11cc083000601ac36a84ad27f613e444588912262210427d95b90ae6163c11b82390ab239b40f788a51c69156636a85588b1f03d45d38341269115668598a8f1ed913ee73a90b31f2513e67288a8f1e7d12b63118f5125522d8213ec6d50b1d08ae115915d032e1b540a6827d060208f42228bdd06b62ec2180c5f3088509f60cb822b22ba1b540a6827d047a111419b8ba6857b3a9476081e51d2d0a3604f8f9303ca3cba13ec22b008213e2115c1970daa0534115859684ef08f42228a9c84575a9436a807f067e0af44e1827d04ee390c71285ed0456153a13bc6d504ed09f636a81fb0cf22e9c138c27104da09f213bcc2f04ee3b0479492750ab23bea13bc6d500060a3414b8b6304d209dc1398ba718422c9c25693d50ffe21ec288428d8ab22fba0cbc14d0c9e3b2c1808f5b032e0a34a758c3b016a57c4798428d832e01140a6864f1d960c047ad806b017239dc27d86d1051a3cc40f193ef1ae61f5a146c4351b0e36046c2820703fe3c1401d81ed21124214850896d0fbe1f5c38e96cf0f7e1fec2f48fdb051a23920ffc1372daa07fa27dce771eb602d40f880c30fbe21042ca4197829a193c765962f029a3dd43278ecb060236046c28e77275e1f7c3eb9083118213ec0cb84350a4a1b4404b8fd527f2199c31d86390d8a1e7447284dd2dad065e7ba8dfb032d13ee0a68f751cee193c76593af0fae1f7c8418d811b0a3e7c27d843509b63fc4b678fd505824fe227dcf751cee0c049d787df007a3d6c05a84af03e2065c27d83b9014e3c1227dc85f08a21a74b0841979cee3d6c05a93af032e1f7a180c06b01fe5bc413fc30122ba39dc07f8213099a403c13f8f05043e08bc4708f308603457473b8f75007a02d418084fb1e610c067ba915d1cee02e40fd81f5045e0c04b41464f829a1a1c345864f1bf653ac05a8a6f1eb51a2e7ad822725763dd2343c14d22ba193a250d4690fae430a180c4a11e09082e03881ab22de082a068c62301a1082e29281ab0416066c56785b9091e0c048a4909d093217ec13e46738a4219ca342c3ed159e2d9cb9146838a421a44b8897650cde573a340c059222d19fe0018e268cf71b548664679843e5ba46178613243630da186c30d217113061a281cd016905a63be81692dd1128600d80b5067e07cca368b5f2952111c22d40d5a626012c06a44558bda1982186cf572abe579206ac56b2626081400d80d526d2402c99d84a107de0c5419b84552a2a0c32250c2430982488425046778a720c2c3248692894312841864169967e05a21c2c9430ba601042b583848ce70e5c335c64924bd19a6467936115e503460688af28ccb4c1476444078bca101c2f1466383c2500a330d1bd068a) (q (ReplayFast.packedGroup 6 0x606272808a81ab4574003408ba5d23e22003c001045a06040038e65000616b4733400781aa06040038001011604a40d38791153207d42b185b70a2a40a42fe80170b4a152428385050b9e14043da84c7036107d67a486230d9e2c1a0dbc05908ad069e0018129013e37fc3118c4d034d022e00080070302035404541978d9e0aa2045c22d032e06dc0fa80470a46515c2e780972b7201ac04541f59e92188c4938581111644c454c90891de5065e09281b7032e04940db852300e208b47a48623157e3f2c2e041b7a0b613920d3cf231532081c77a81ed1515065e8ef80710a3213c20c0c007000239a406a8f4d0f223e242b181811dee42243eb8fc525be566479241818ac623ec6b1822d1006171410c860505a2007c0a6c5ef22e90356b528006815314f42a48386800f000400380a901aa04a40a681810006061473341818302061628a9153034d06060018dff013e00d431190710a1a454c19f8abe829b1d747328dfd1e9200d431181f11bf6562a06ac75d20b639947a482e5216502a606a8007029a08b405481698ac616dc28a8b8f085e0a4c8a9833f2f4a048c04b862d08c20e5a054c5630006357c2db948d300214b414985e50cae191c19f80a904e65e920a6c003045a39946ad8dfd1f0e42b43ef90830336053460b86710bb105363ae8e6500063e1c29091ad1de607cc75c812309423c846fd82c481ab416c06a41318e82142206ac00700063e1c116820a800f3e240038f4d20b604a406a8e011cd21d742b1805f029a3c942db8c4b1dee490c0c9850d22a60cfc0988f68829b136cb98875c800f001c06acf8d00a708b42d640079cd21d7426d92ed2e623c92000c14d00023e8c003856b00a653ac10d8f772d4a3d741808f3304460354708906f15323c1a06ad0f125763b32029c14d0002001c7d18d7500a63d7426c8fa3000e1b4c7ae8623040a58142388b8c80a735d42b5821100a63ccc1b58ecd010303e40c0943e80a71b4c8ae8e1121ee3b3402c856b2aba1df40b4806f0462129c0c240079f4639e400380531eba188c0408f3303c61b4ca6b40819eba39e436980bb0c46000c7d08d8f29da2a3c4458f77226242b49a580c11c223c1c019807103fd014eb5280079f4639e46ba80071eba188c0f880c32262222c57940079f46365c0038f331aea39e40f580c30fae435c76691311116000c7d08d8f0da615fc2869457012e173c8d686711e0e427447097172bad001e6ba8fa31cf2000c7d081fb0be60cec0038e11215a1f5c7e388cf1d9a15cc1bb95b7224e49143d540078da62d8c0f992a91e0d00060a680070002014c0cb80810daa035431194ed1116110c2f38a37109d0356a7586d51bd2063c79f408180a6001c0a68197000203540db81f50daa020431182690472000c36a8623046e15ac0018b8d0ce60a32134c6d504d108e661780cb160d020600182370daa37a47a881c10bda02040ef949d1256032c4e140818daa15ac0408673013d02060e08f51066e3cfca9f89c316c600e40408bf083eb065c0298001000e053406a81f5040a000c11b86d50ad608e431194ed1126205c13484b705b208ac7c98f03095e13f2134c337185d08e606a8003046e027c115c5f30ad602dc2b982ff17fa408c31883aa83eb000c36a856b1bd23814706862329da22444498841102e44541a0918d2792087c87281ef05b2372a0cbc14d000e00040298e0f032e37eca75818f1ee9065e7ad8e0f01aa02d425781971e62088c0f285e11e0a085c6fd8b7f22422d020cbcf5b016a12bc6fd8205016a3d6c707856b032e12dc16c8f05032607bc58d912516fd065e10280b52c0a0cdc78281ef16c5035609388b7032e3d6c13c8f050fca0354402952e832f1b5406a827680a7000402996a52195060625b833682af3cbc7c981e91e05014eb52815700a6053400380030daa0004108856b030212dc179819717ba0d6c62281f519b2335c33941f58daa016499993b901ba021c3f58b2b118209b45d886131199065e6dd83b11c09060636a8337047105ae7b988531d91055e000856b0be60e1c2f98001042215acaae931702d2006c13883c680a70004108856b000e053402980f9096e50fcb52833680a73b2c02996a509823cc2029cdfb0ad617cc1c380b52726169caae8e0f1d9601641088169262e0d1446791b300de581410f812b23a21f9421b84391e0a001421e4001800e05340ab86d5032e04a400086251ca100060a6800702ae065c00086d5025224a456181f50ae601dc85b805301de05f40c3818128ae143414b969d03be21140198035007a00c40b582ad1be5014e0a6800702ae065c094800103ea01dc36a8ac306725a549f9850d051e5a7401980350076014c6e541f58006027c70686230c6506962868667012d000636a81a50daa04a433d8ac3067200043118aeb1d4906967288da70d0238920cbd6a503ea05340cb81570daa001c1158da71cda390c2f6826903be0692134ce430bda09a413e8bee855328dc47e427d8daa3cb402a81a30ed65c6c94b9083138624fc448833f056215fc043899a84d3000c73a80771c8617b405c86d512da2d8c94b8d5126be0cfc3b586370a1a515c796880d05521a4a115c1f5029a055c36a833b0c0e2b0c4e1822b01862d8c3eb8269069908ae5f7811d0b76068c6138b270b52225446a85571869) (ReplayFast.packedGroup 6 0x8dc01a82e105fa3d74be98f33182e148433894570b9e0b1a170c003046e00d43678c170a4219c4a2b85cf21421dac3738efe8473000c0cf8239271e3e82166c213138106de2bb81b71ca2016c73c8569002a39d465a80b90dba070e29084f70aa216e40e141b7a71e39e465a83bd1c86067c73a908d11623cf20cfc4d50dce01dc11a921c831b08c42bb822d033e5fe42bb8121036e0b841668cd91d4a3b040f8878d1dce3ac42a88c0305120d840c642e1800600d44568ec91d9a14843678191214218dc3b586e72e8a2b0c1c487b4833f15dc1168231271e067a169cfcf2c2d067e0db8035059a067c76642cd8fc606da150c2130f2e410cb5541b79c4a0a840018e7500b206dc73c852124ae4c0c72d41b7836e3942150ce25000639d465a85210542223c72d8305059a07ec2fa86e71c665d14a0b877d0cd61c42166ce351c8604bc40c882f03be2fbc20c832109921e4423d42a180065b9c73a42318aee08b41188053059a0a8498d852d0b6e1b9c30b85db0bca17340d883dd061e56d2150d2b93002041460892ed0b6e158ca46852d0c6e191c32b84ed085e453400b90c10bfa08d4109815f07ee064419e82a11ae90b3695c8577059a027c001805b1cf90b362bb822d30020b340018e7c859b158c36785b7291a14b498d86370c8e195c217914d218217f4109876b0d3e22c445a886d103a0b3428784b8859b397471b87cb1cdd0b1640186470cae464a160d0ad03261382013d4570a1a5cbc01342a9871645ea0d2c7df22622304445915b034a4cc2118c577045a014c1548855000608c495c8ece84630aa4001803500b20b0404f8227253a4e2c90f850d03e23fd411842c1a5da000c2b192b91e6e475c9638f0a85530aa433f82b180b2000c65c86cf222e027c9768e452732004440c81df13050aa600192b91cf906460c890ac80a715dc02942638a2a454c70f87d91c322e3c31b9029002e16dc2b192ed0552386c7119719116222d4ad3881d0026098a147c5b7205214545c785a5051d04c63a181308553084c15442ada422140c58a42a9885e26b48bf8bd485430dfc13a85e4851f192c32e85b70aca10bc9d892f6851b054c888427f8b8a312a13ec52d22ea13aa13cc271222d09de2bb81290b4509c62bb82698d9a001a126c3c51f9e09320c4c765031109368e393710682106407680f300465f6211cc035033d08c667d8f0b227a3bf2115c1f50a15082e4478f7683eb15cc03b85cf01dd0746418962283573b3493d8eb0833f1b3c7f24197915a36ea0c6ce892426372a0c4c76705fd06166028b6b01962b3209bc5390db24b54ada86af07ba0fa426b87b481ff1b4421140b3a0b601b2055c7fb20b102a60b0934a80db02ac05980a91ab603fc036808503563d9450696a0815704dc8ae80aa826f061405440ab81663e1c26d80a9016639943ae806d035654a40558f671de604dc5c887e11e4102a603686d901663e240d5818900063e1c0388f0122de02a20c4c539035602cc7c48eb900fe1d740018f8700e23c048b78e65067e3d9c2f284a11e4200bc05385b903f616aa054c339015102ce05980450616111c12680b3a2ba01b4042819f031a396c059915d195e32cc27a86cd048e38941a292e50dee131495d930329a220cc41b82cd0922018417182eb103a20ec42583d703120dcc43188af1c6a528c3e593c6831b067c036808501660634b668eb0831b01b436c806d031a065c17e418d80da3dd46c08d851d961b640c640a98a4a084c0549431099a1e445cc94bd0b3650dc23f866f0e66405c3d7419fa2ba067c03681d1015620440fa800315963dca0fac06d0db209fc0e8c1d100062bac76441d19d963e7c0e88f74833f196c73b4149877207cc0a441978d9a000c8ae807f014e5f2c0608aab0fbe14444608877115621a431f94a30b85063617e8161275d02ae03580ff0086067c05541898086067c43041618fbe05843eb418580da02140594181a256030a0b9c0031cb905460018fa081ab2f7427140ad8082250c8a494cc80db02b4780806d015903365758eb0815b001c91880ac816756e407f8172815b02b42918007033606ac56785690f1a1ed43d584990f421c243b0914920d202ca056c0070d3602b401081ab0a72178c2f284b3049a2b3c2cd8569019902b600381ab0ad21e347788f2d2aba035405a8539049a178c2f287b509321eac169859b0b4e1e8431b86450ba21c243b08c33072e062483497bb03be02b417180331e623c140a88f7481ab15a41c384cd042617c4b869782811712640c64007800e00047c8808b01aa05a600080071f150356026800320523e3a045c001000e3e44735808b1e9e000c7c780d51c0604a46268f271f1616dcb00818481ab416c7c5408b800e00047c8822d00063e3c7c5905b2d4a05a2003c00725d20206000800701023e240458f490c4603540c081f51e4217b40cb41f59ab608aa0c0c623024e37ec58340d58c4608b422e8eb9044e03546fd859e81ab174c2b58523040a52ac1c286850ce5022e2728f888103001c97480d50002001c045822d030215ac10896a50eba07d40408d5b045a15ac10883970df637f475c85210ce6123c7b382e3007237eca5d41f59ab615ac10883970df61434339866f091e46b47b3868905c63bcc31b83b90542207445a9718834f03e485b84d3210d))))) (q (q (q (ReplayFast.packedGroup 6 0x1e40298dfd0102013400190291bfd020603c8053000637fc6fe83f900f2014c04080031bfe02e46fe8c7b0aee08b46f8814f0a8e380a0a7c07900a6368c2c98dfc810301e402980031bfe37f41fc807900a636dc6d180c91be1014e029807909ca01e4029819f029e02047c58577045a356c2b980b705c902066ad85770d3637ec0e18f490c4653b4444808110fe083c60b85c70cde57bc0de41c38aee356c11681a781f208449e481a705ba305a0cfc14f00f2014c2bb81c31f16067c8cf8f668387067c7b394eb0eba1a6c75c80590ad609e47a48bdd21c607343f28f2120ca5c74aae419f911e3ae20a7c1c300a601e42bb822d029e097c7c5414f80f2014c272819f0a42305c337866703860a5473280351ab635646aa8577045a37ec0a7969503224284b5f81290e3a137c26e82a10c821d2c90a414f806a1d740c890a12d7e1c743b6814e8387014c03c8f6700f2014c272819f0ae602e46ad8577045a1484a2b85cb03860ab47c541c3833e01e402984e5182e199c2b98e65006a35646aa85771bf64ebc3ef87d7226206940c890a12d7e23047e2888b068218e431d801109ba1b14a5083770f3a184c79088e503d635c20cfc07900a63ae43f18e6480a74ba402941578cea001a029c07902ae014c00192b91f1d055e001805310aa399a0a7c4df09ba214203cc57700f2053c0ab819f01f64fa42b583b31be622dc6e58e052dfa376c1b4841f002a15cc706419f80f2053c6dd8157190a067c6f4822704523844195878d04122bdc77386511be60a240e1834f253608145fd81d10fc908a66dd819f1bd2089c5cb41c38476376a0cfc56b120204447fe8e051142372c1b48df31bb607a409791a52339055e03c814f02ae065e0018e0c82af053c03c8577045a065c70886dd0ad2055c05c8c850385065e0ab857700b6067c6f44157832e369a0a7d2e900f2014c0a78157013e15dc00a805b257238520abc07900a608a40a78577045a000c0828da91c2a48146fa82311b9a055c1618e06845315dc116814f00061b3c6468da9058a373411498011be908a608281571c0e132410992ed1916321c6ee811d005a238460587df0452253c4ab896d0f7e0e348e384851295055e09681f31bba08bc126414f800636a44568dbc828f000c70a412d85a65f5203cc14700f203ec0a792e9025a15ac1d993e9116e055c04f80031f263c0c7b98fa103260ee419597aa82af03ec45b937b21ee118c7d08f771e0e3ccc26d805f08c904b607d856b27d222dc1d9812d013e000c7c98f031ee6064c0f783b904163cbc1028a62825b15ac1d980fb116e4fa487b90af002e08d4801812d1ee63c6c7b682b51dd504b6a1f8211116e0aa49f4856b025a3e4c77d81571e5104b611583b904723cbc68a8d1909b6017c367812d2746169c2dc83d5049e0ae47f8884d11621efcb8d844126e10ae6367850f0bce180c3b5971b1162420c43688910af64f72127c0d316ea062c1c88282847310741e0422b9e063b5c26d96912c2d082e1868c0082af136c02f91b8829f01e40a38577045a03ec9f48573083e08ac07d857327920d4c03b8aa12b72242410884cf26ee0a0a03cc1470aee08b403c92e9029e000c764414f816e15dc001814f09a23e820a7c00300b21b3c0a7856b12020444108836926ba3e4c0ab88a111ee3cbc78184651ee501e60a38577045a436c03c856b05e6082c11c82050836093c7668e891d4a0cac847819320164cecb9d82b8849f081420d82a90be6016412782d10326438c3f387cf01120b8c102841b0be63e6c17e868285a33e6c783424f840a17cc7cd8f5c8473082c179844504723a2474b906f1d4908e602c91110fca1f9c3f488050f9e226c11c841b03be093c16d946b2f0e0b4216dcf0719ee3482127c3af038108e6154823900b21484127819301120b8c16886dd2eca05e40c980590c4641bc51581ef1e510b4696f8f32849f3c1c76b86dd0c46187c3cd8e70847301647ae81c11dc20ebc0f48f510dba100a105d37b02220b6c450820a80f3436c2b582390d9e0b6c75282eb040a106c0738eb10c4653b4744888b1126064c8328091102e01e414e955b1d82169c0f7824e80f314842fa8ea519b2006c00b93692016127410f824304ba061c03c81ef0a123b04337877f0852410c16842eb85b63a943678e97088a08f4311906f0bda3a2447e88b72a7e0e4c4c342db8ad6240408890af04220da49ae8ec1114200cc74b8e8903d23ac4175812f0316585c20e827b05b620d211cc30f00b21b3c18991170ad6081420d805904710c4e1878445047a1b3c02c911703824e643738986861f15ac480811106d2228402c834f26063c6c0e68f6c85734dec7528e891d621b7418785f3040a55647588e891d82073c15c430fa6f63a9474b8403025e3b04bb5830da9961fe2179c049042e22fc20d820b1d990bae744856b120204441b48ec111423a5c75881e9025e0ee491c9616855300e401b8eea84734c0c79f4231803230420c6c5ef0c69051e2bb822d0462051c0c641b78dc25f720a3c1b7000608dc01a857704720aa404f805b1f421b742a88c031a4213dc31b8f031ee6169cbba81471f250b9629082e1a8ae0b1e2e582ad874e1542154c57300ee000c11b80b9058e1b7429094570b96173c1d382ad0d260c3c15442c78ae601dc0db82390006) (ReplayFast.packedGroup 6 0x224c40b93431e5e582427e8f0283234ba4115802780a6000c9748237003a1b5460b86670cde009c14a804b2162064416f85ed03510646001801d00a61b540afd4ed11162244832883111820332013cc170cde148402992e906c611d42b594570b8e199c0298003046e0d8c00e869b0aee020c0c88623000e3cfc33e8bfd072e0bb4013821b042e057c0658f5108ee3b820c8c053000608dc00e93fb111622444449065103621040c8887f0682463410f86210c3a1ce42f685eb0bd206940d4cbfd03810696029801d0daa069417683a50d461a84a4c97cc834b000c11b8bfd1e350646460915b003905c620e81b882d705ac02988cf0fd623043f2883120ca000c00e86d5052a03320b4d5eb2e35051eb27883d107641944188881019b1a84351871d1fb6576c14581da810f02f401a80c100f61f7c841801d153e014a03dc05300060074066829500f639d485687df1182420c01a80031af235f436a819102d24fe41a4871d03b65afc36284df09ba1e74428407b80a60074043807b1c4a016436a88cf069619a4a6087e50c1646f203dc08700a6007436a8035215a44c4445807b1702051a03dc087019a014c00e90ad0fae3f1c3ef88c121060a5400186d503224fe4467876b0e3a335c66c819b02d20d041a4807b03b608e20b4c191215a1f7c84193f90e3a230442080030daa456c1b882e903b5021e029801d0daa0d8c2bb808702524f241a081691ca253b444888c112c2456a0b4c1a52159021e00e80530daa093c28680970cce021c1a38170810f014c0018237003a1a6c2bb8363035205a410785cf1962143404b8671213a19f43338573019a1b54043827b22b61b141a083650f364f248c683770f5e09b4721876b126e5a0213dc0970ce232c403b8573000608dc45e906501225c6c3b58f2d2c2a1ebc71a83f526ee486c20b85e52d6e5b6c1da85a717de034a127c01d0d3615dc0298363035205a41078cb1000608dc36a944b1116224483288c12e361dac60b85cf0cce19c411cc6c5213a5baa0edc48d0cd906a600e80770ae6014c36a8035215a4e5485087df034a14343b588c10682025c5ec86672dd9051ea768ea4819b014c001801d0daa06a4029801d0daa0a043ef88c1050614348a180cc803b00740ed81470006076c00e8e0d2452076c00e8e0d00a636a411c8df524b61434226423983b600746d496cd00a5076e001801d03b63e84974823903b6000c00e98011f4108e60ed80530006007473e8f7b05da3e841c1948c83b74ae4029801d0042000c0ed825f1ee508ae02986d3000606a60c78f72803b00741158e1121b608ac00e8e111b5a0fe402981a9045600746e08e111bf24ebc3eb91311f8a222c12794ed1bde1f649768dd124ce3782115c1a9003a0084115827b21b636ec6f98c852576089c15a8de88457008400e81a9051e08aa118c6d30dee4c0c7f3866700ae479ca25422b80a636ec5758da6835308ac00e8e110352159c17d822b003a37e400e822b1c22014c28b898f012d08ae0d490630352007402986d3068e08c4025846f066253aca74822b1bd108c602983470da637cc97284c5106e1e6c41d878d00a61b4c1b984a70db21ec2115ce052bce376a0d4c01d0042014c0d480d51b5906a60d485770456014a0d4c0531b4e03562798238803b035486d801d0352035402983630aee048c1fc836306720d6c1a38ab4803b035428a8565004223ac3299199002e00742de85b10262440416a41a981aa08c40a2c5170352025c33a81448463035402983630aee08c409482a0846308c42b995b901720354010805306c6145cb4a80970cde158c7fa9153080a0bfc19c86990eca1be43ac9069286e35d41ea8c2285430d8c2d142798da642ac579423181aa418c06a857700a60084115c3630a2e5a5404b822b0251035602983630aee0a8406a823104f209ee02983630aee467a118c05304f6008415080d5066211bc93d85732b7202dc60b85210cde515c2e785cb042e0dd418485b90362179206ac0530462035473c923f1d990ab630593a081ab014c118857706c6048c36986d901a908c60298021046239e485687df118208e63698239089908c62bb805306c608c4b2442a180a6008415080cd055a3ddc766834505da01641279332855b0ab42bb80530da60d8c6a586d901aa049c15ac211132d0ab60ed8052819b076c0668e5a8543014c01082a1055a3ddc127818e855b56e40298363182e1484337969328ae172c2b6839925950a860298021054239e4b668f76854315ccadc80b900a60d8c2bb8569182e1484337969328ae04a42e5848b074e0dd419a87930b7256442fe428383b6113472d4281831e42b472d427b86c615dc13cc2fd000105b607d93e88057083480885bb03463044027904f02da09ec8c8802b092e1022127c3630aee1b3400041f5a68a22c2013c1f5004d09361098996847712bc5f194ec847314348a14231982e08ae290822b28ad06866cd8da51b3a0684a04422b8b9e56e433886d92d4d067e3c6819e8453169c2c141d186664d5a0e6c569029d070e20e8221038507161138b9329d9070e1a7929b0fca2014418831f038906f60f589fc834337246ce81e91b35067e26586ef1de247d20a7c6e10f1a5e6435b95bf1de217f431782808103242410681a1099e0a0a03ccaa1216e08fc1ef83f480a7)) (q (ReplayFast.packedGroup 6 0x714012402f801a1a6c01081cc804b01b401280a101923cfa012c025005e1b34036809f00c3007400692f90ada0104038852502621a6c0108b3b0f1a15442c185af0f6a491c24c92cb0f12032c0564025805e01b472586d3004a3932017c06d005e003406c80a11e7e4aec2258444805f01b401780d9001a15dc726812506961b64271402f80da003400e92f91c96009600e800d25f2027c34d802106225da471685512ff218dc0298e4e801b0034050857705fa0094000c36300010096050800d004a39e400e807f0aee11247c580d900063e84038802f1eba148c311822700c23ddc18192b52ed2062c6208f0680c300340508f8b00c25fe46ba4061814200340128e79007a007403f8449005e3d7411386231b1236340f893af243e4f7c83887d70fba002c0308063104251a44098f3304ba0984954840109523c1c42583b9104a0bdc14f402f801a028400e916b1f150096050800d004a00742bb836301663d740018fa108ba03447664025801a028400e80411f1604341cf8150801b0094006802f00d2023c06680d5003a15dc05e836301660d7405080030daa5f1c78140cd811e003401786d507a2563c047800d014200749d793ef08d23baa047c00d005e0094034801d0aee0d8c059808381aa027a034c0030aee00741b180b3017a028476481251d4a0c1c1e88e88805f009400680a1003a01fc2bb808300d2148c04781012a4a249ca2b8f4929da171c311888b111244c443f90892bde00ba047c01d0a46028475c830323625da4752808f1d1102be05d81fe815300ecb854083804a0034050801d0aee114c0418101124e02cc83b8f4881070074050802508a6003475c80a902ee3a92034c0250006028400e80691d91015e050801d1e9204047524025915a003602b8083004a09c42bb801d0166003405780cd09ea0a540af801d08ba055e0508ea4819b02bc00680cd0105051e11d8ec2828b054c0e085ed0a9d045e2b590ea81070034012827100ae020c057800329da222c41892e501420074758845d1ee502be006802500ae020c00680250142007475c845d265a30ec7c38ef32f8a3c82041c577003a02cc050809f08ba3a9202bc02504e2071400e8577004a02cc04f852500e204c4006856b015e086c0418056815f00340128271015e188c2c080d90142089c4448fc717ba037a057c56b0aee007405980a11e923d44207834b2e361dac0538ee1280e43ac0e04057935a19bca5e85490885009600e800d021a015c1d0801d021a0c8c0124057803a0034020829d001a015c00e810d00820e7c08080a9013e52ac0018ec31d66494474c4057803a00340868041073e0c44054809f0c4614e4bdb80af0316015c51581df0ad614c2006c0a1003a01b4728811704e23994a7680031122222473a88c10a4a00348a18e24822f02840368e510c4600740808e25044e2e52066c6d50aee00741b180b3013e53b444988170c46000c05094eb1f264d0c7978c3b0cc902a68b5801c80db0074050857700da045c00e80a10aee45a403640a1a0b60072043c6e1246901ee092835b0901014e8ce95210f9500ce00e86d30651009e0659572803b009c0198197004e00cc63f8c83003a014c0438dbb01a205146f4944b0a1a46b46e5807b0152369a03dc0270066007402980870daa36ec0a280d11bd208446408c850ad60e5c31384f52896144443c8883084a01ec38e86410ed6180c2a48230810f00cc013801d1902321402986d5010e37a40d38da70a42305c0cd91ad0cce19c46e5909d00764d2c85087df0ed62304b764087803a014c36a94ed09ea021a03dc027006636ec0298b57003900ce050805300f6000c00e80270066321c6458dbd02c24ebc9a58df526ea3732019c05300f600748148b8f006617da050c07b004e028406681df0ac64bb415b92c71b910336029807b003a0a5c940850d0c6e522a050c0a10006009c06686231bd5033603d80bd00a60d8c13b40a180a601ec00e93fb019a222c2f391310142030a066c053003a01ec31593fa80f701ec01380031b52009c001801d00a61b54066809f188e08446de840f0b6e186a066c6230006014c00e93fb010f222c448906510622304066407b804e007402986d500f6436c6cc8087171d0516448888911820032066c01d00a61b5497280cc810f18dc212407b8a2a025c3338027003a014c36a814507f21bdc6d04027804e01ec0438003003a051c0ab8e27196e0ac20abc02700f60fe4013807b028e021c029801d0daa523431b815705da52442c68e1d192e098a0abc02700f6021c65385ac828f021c013807b0006051c0ab98011cb9055e00e80530006021c013807b0daa00e417685630a5a52342db863709da52447ea82a300365a2404f4147804e01ec28b8097003a014c1b1869b0aee055ca464027804e4ba40a3805300063b240b5801c828f06449748027028e0164013829525d2014c001801d0daa0d8c5ee80dd0fca419499982e901ae3f54b8d871d03b5051e66c8cd7052a1484001801d00a61b541b18bdd0ad653ac76081471d4a08441cb866f0c925964347855305c6180c1b8876b02d1064601392e90322007402986d500b20d8c5ee86692982184c30586608323009c9748053003a1b540c78eb0804f014c001801d0daa15dc97480270322012ca7590b11f26117c31194ed095e) (q (ReplayFast.packedGroup 6 0x4c0c05843bb8696233c8c1927302c202cc0a943b1915a020c06c806d06960bb455185d715910ebe179916b046d0eae02c834b29810ea60618fbf27f10e9e12386f2874b14d4b584395a43a0e54ada43a3879202d21a6c55d0bf90b762ae834d0b6e149c82d854911da047c16e85fc87431b7c26542158a5a158ca4685b70c6e191c32b842f04290e7e2af93b50db6195490743998dc6036a13ec0b504262a5c3c290c10bde09f21c8c6e328f50e368b58344871317b420e914703910e1613c805b05050e0e080805b04c50dde00a813086e3040400a814e86c3087c28940a9834a02a40b0435d81860d4c3ef4357abe206421a9c3470da2420c42087bf1faa0dc47ed8637155d063e0c780b0838f0e8c12f418183d6072c0e3843b043e466c0c0434d8a4e156c82d811f0b150d26b0080b48407080c7b841958b6e158c82d819f04f204c4a10827b006e064c26d92c505de1f9428680911036454c27580830c6e06542e480b4868b340405943438ba206b43de430d861a02d219dc3691202064416780b4867308448e9431f86d20c7c0b043379a0238b2196c12f03c251220cac279100a4b7c13b820703290ca6b34832d05fd0c7e2b5915d12024d7405a831f03490c8605980c8863f10742f6812f03d2417ca4e880b002652ba05dc0bb0be60bfa189c32f2cd50c462ae97a6861f02d4a7580b0861b028492881608613023c9288176860f408406141dda65e0772021d4eb1aea036410b835b008651e40e180e702dd010e6ba80d901ce010c6f04303824e22da051c35b01450a8e15180c485f7419c06e42f79f86037a179c0b3046d0006366800082f32df40bc42df96f60b7a175ca492c0909fe2b1827e81c70f7407140298052116a172c0b306b90b8636c858685bf15ac2434149843e42e40a9414397221f7c3ed88210fea050c4538431007a052216ec6ab0b210b6e257836c822b04549f442d580720164176907885a715ac1ea872d0e6657f20f2c1c30321010e21a8247044207940218b3303090b4654a911b15990b1e294865311d9070e0f281c2858b37a47ae88531e7d0b0e294831102361ba4bb78fd8826b02c4b7e81908007000c09a42b98006442215bc00312410ad600191028563000c5f042a380065732150c0032b510a5e0018c8e851f000c64840b5800602d2145c00319750a0e0018e7e8503000c67e427b800636aa13cc0031ca909de0018e4684e3000c69d426d8006337a131c0031c2d09860018f7c84bf000c7d2425d80063d8a127c0031e1908ee0018f908473000c7c442378006383a118c0031b0108ae0018d84841f000c7d141ff80063e7a0fcc0031eb507160018eca8373000c78241a98006360a0d3c0031b0d06960018dce833f000c71c419b80063b920ccc0031ded065e0018f4c8323000c798417780063b620b9c0031d3505be0018f3882d7000c78e41698006347a0b0c0031bbd057e0018f3482af000c792415180063c220a7c0031c25051e0018f788263000c73d40d580063e32068c0031b2503360018dec8193000c70040b180063dd2056c0031ed102860018df6813f000c7a1408f80063bb2041c0031cbd01ee0018d4e80e3000c73b406d800639a2034c003197901860018e8a80af000c754403380063372017c0031b7d00960018e288043000c768401d80063af2006c34f083a5db406e4003805e008401280a1003a015c31180030a4a515c06a85c7001a114c01e80c10fbe1f5c89887bf10fe222c8e394ed06821b04ad7918c801b07e400640038042000c00e802f020200340508f8700660ff202bc577003a00bc08080b3004200940418056805f007401080bd0aee00bc059812500d201842ee8623004a028475c8eb10da62a3a034c577003a00bc059802502ad00be00686dd004a02843c68003005e3b22030c0210006091c05e80250aee003475d86d30db201ea010c01d00d200842bb800d25f202cc03040698aee0074006802125f202cc04f853900da43b417180690c460d1c13c406d804a15dc00e800d00424be4059809f00063aec36980411676051a010c01d0a72023c036800d0d36008403881310ae602e4170406d8aee007403683630166023c36980251c3a0494a7685dd1116589c70f408f8aee007403683630166027c3698003001a1a6c01094ed111620c412f84e680db003434d8021003a01b405c81011956000c7338573058e2e62036c00d0ad2009434d80210aee007464c8e210dba0c448b592d5014e160cbfc878d029e491c10e85af011e02ec2ba83a680d3028400e8069020205bc22e84e480d3009400680a1003a3ae497c8e24804b0074012830b07760032031c78f0b65010e59b8b9c804b018c369802500d201b2012c06d01920092017c08f005d0096012862300da0094001824701b2028400e8f73044e0c44292807125361f943f491311026422477580430162062c0cc84b504ba3c6c0ef886480db018c36986cd004a091c06c800d0d3600842bb806d11f61e342658ef1015a01840cf85750b5e0e9a056c00d00c601b43c686cd1de21a6c01084cb004a091c06c8577024a188c1138a9b248e08f43da8207223501b600e800d25f2018c366878d005e01b4047c01d0a463bc4006869b00420c44bdd87b5093219c4971877080db00949a0817280d302840648f6680c3003436c806080c7) (ReplayFast.packedGroup 6 0x16dc18a4027808601bc013802b1a523bca015d16700dd009e01384a7000a1a6c01581230002233c1d587e50f36547a091c02b00b2009c253800506961b44a60879b01bd00ae01581a520b606e2081c443016900ae081824722ba0ce40158dc68207040c6e28d2928fa340c1cf81448207009c00291950fd6230446680e18f36129c06fc6e50f65009e0138043915a38d4456819f225e416c717888f1b35009e0378043292e0ce489780271de5010e69480050086459c779834b0da225dc015406fa5d206e2013c0271dc1010e6948eea805700ac00288531a52372c0158d2922ba3b82015c005115a067c19b8e2d1b36214cb838e30804f089c002834b15f5001601580430ac2001403780e10b0a1e342a480270c0501be0159025000b001428e802a800b00ac06f8043000a01bc7c78e03021e3404a5588b71e9e3c9c1288ef880df01bc0028043005638541a5810f28f252ac45b81df1e6e502478540058056010c69480df000a3e2a070c043262a00aa002c02b008634a4002853305aa0bf42c883c702263c1c0c98f5c81bf00ac8b380438056001445680430a66037cb8386e92ec2558472b8dad28424a2c3f387cf1cf229342db8e3b03260a9c171978f238256d206fc043115a00ac06f851d1cf9037e45680431cd601be1a581030009010e01580432e0e00ac03780430dc6036481289790f1a07540e6408d87e60f840d88ace80df00ac299802b00861b8c1c893b30a92152cab8806f0b7608747cd406f8056010c37183c32765010e015855f008601bc10987990c06152404c406f80de00ac0218d01000a0a5445680d9011a037c1a581a1005622b4680979328423f8c3f58841000a0bb41a586db06da129c90b40df808600ac2af8c8880df22b42aa40438056001445680431c9a5e4c09e8e528087010c45680d900560b747324053826e0822021c34b000a089c0ce80de80570014456802b050622b4021806d00a606741e24053915a010c036805304f206748ca4053915a17cc06c804301c20a541a28c1103f6556413d819f039e0ec405a4043915a4d0413c806905161e348f581b71e5a18dc05a8053033d00ae002802b00de010c06c82b702460904190412380de010c2b6878d2aba589c3f283ba80df01bc0918d3904e2265a037c12321d2091c0374123840a0844037c1532575010e1958363045a0732015c00524fe00ac87182628057457412e82272576001617580430056001412e88ad050653ac05a804b069e01bca9f94e9049e05bc20e822105ee0cb2037c04305d600ac1a7800504ba22b414194eb016a012c06c832306b608ec25781c3232a05bc3f287eb040a582498988311082093c093933706da07bc20c82e316d6578c9b48539092e2d9c17c400580860bac456802b050653ac05a804b0ad6457485782630476016446787e5012220c48bc94c91fb610640b78005001e4b6c9c9824f0002169c8f9806e80570acc456856900d20a2c06c812305220d6c01580b5080208944568279069e03641138a952ab208f2015c0d905220d6c15988ad02460d3c2b4878d05a200acaae819f280e09da168c8ad086a01b406c8279095e089c1684291856622b414583f082470acc06c977701c304941a2812280870bac18583d100860c2ca4b856101c25e447c740e1852203846ba4291a9d60c2a070c36b01c2010c1858339052212bc1a18de11e6e0164aab86cd00dd0d0e185804306d60ce4148843501c20814b0485f3022e408c98b85a702560b7c70a8f0b15c6150c46742df85be15bc28d85028523070469f82df1ec10386021830b292e043ca3c81df1a0622dca3e8f371f1e3c2c097915080870c2ca4b85610086043c57e8d750672043c45b8d0328f2077c29a85910d9a0a4479380e11df10a4614884af07010a46032806e80870c2ca4b83431c060ce4a75834b0a6637bc6ba84af0086374446c87e910261f9440294eb1aea07bc2578c9509ea012c05b822711a2096c6f0818b17fa0a4420343438dca44bc1859497067253ac6ba83430fd2204c7c58f5d044e12bc1e38f0708e2511a1e3c2172ef50d0e9628fcd06963d3a185c8ad078e44bc73c40ebaeb21b948258533008a0c2c0538677068656d404983ef07d20be4075921d06222d9a200c70b0df6193455643a18caa0e821f8c32503990f1e3c683c685d722b406c840101060984202821122ba0284175808f07e243a40b543f18ad60b3c09780b5105e1e6419984190c060fc4ac842eb85d61032202c8ad0106027c20480ad232a1f944028417080a023a20bc09f25be112c0b5440980f622b42418082880322b42008e61115a1502200d16708021022207c2170dca5dea204cd291eed10068ed8401204a044c79f4403821e44b2200c2470802100a202c2170b764a22201c0d91ece3bac0738a491e360dac7b644019ece46543f288050f1a4b7c08b8f1a87fb022428682e307ef1b94348414b8326052a16dc2ed05b50fd6089902487af044cbac43d58db614cc9da96ff242248841998b4524390f4619882d6873f136c7ac43438dca5eea18ad78f0bb647040bf94752b690b5e299839e858f062c1a285e32f1e171c2cd84ff06865e120d6c70d0a4e5e4c36f83450ca65bfc16386890b620b5c0d6831487934b9472d43c78a661b6c32a84bb27690f1645683bb00d90ec61dc83b08783)))) (q (q (ReplayFast.packedGroup 6 0x146d740ff800a387a075c0051d69039e0028e9e81cb001475940e1800a335206ec005199500ce0028032805f00140174025800a0092010c005004102ce0028cc8803b001400e40a79fe207fa020d05b00c6040411c80a720b6018c08080b30082037410781f91bf60f3c257834881bb5a5c020c0a720b6018c08080b30082083c0fc81911bf64fbc1a381e32cae1f7c7f583a901b202d484187bf05c61dac0228fd51fb6180431b828508d90106053905b0ad21bbc944829303be010406cd209016101062f7855300c6040405983ff01b2018c080804101660b9410e40d9865e09bc32f874307e60fb439f823f1745029e02080dc81475bf40ab4041814e010403180f720b6040405981f9047202c4051932d2626077c10d81b9032202d41dc84af093d035e2b582ba814f590403140a5814a09e408e819a814b029413b81e1033d029608e81e302ed028e2b590f080cb00140e24063800a416c0e24059802a057a029c80b0f161efc3ee83b7063900a601b814a804f08dc0dc8f85032100662ae85890a92164408d80190f1a180c01380288033016400c855d0b1215242c8810f004e018c03280a30aba16242a4834d004e1644087806303be06fc02980c30fbe1f5c84188c11faa18dc47480a5055a30bc05396e118c1029e2cd85d107be0fac3da85b509ad02960028ff11d91014e0ef8052814700140d740658b2215740df85fb0a5603acbc780a52e21018e2ae86030bfe1df43c8876b0aba06fc03280630146029c125825501ae446c9d58c5b165e183c2ea8c5481af2edc58e87a50baa2ef43078bb8814f315c3d2911b0f12523c21040a3800a12bc12b824904a6388c5dd8b311d0e08f40be886680c700147558e1d00c646bc74f40658f2215740df8b6301d60cfa031c0050a8a3a9202cc0050032157436686d1004e16442c4810f0a920164301878d1d5638ac3c88d7503e2014a02cc6cd0aba00642c480270da2077c0148053800a15742c8810f037e38ac07592091d6900a62a5855d037e1e3495987b50932018c5a280528033312400c40278232164200cc00520b63ae2006c20505a62d62002c02700b200a48af8019001a0d8c0a0800501b2085c2dd8b0302920a3411e86010fca1dac83286d10696214c06b86a70c520d6c5d685a90e464efc44b4029801a0d8c00c802700b201fc06c8049116e16ec09381a32d0a5a1c01485de80b300640068027000a22b4368834b119e1fac4208059149a2a6473691150a6646b47284059804e22b402c400d804e22b4032800d00b34c6c038400d804e019400c8059115a29345818e43153200347364065804e103c07080270b76442c02490af053a02d499281e503f10066032802701b2028c02480a701ce16fc00c8567238a4d74101821701c9039e05380270146012403280d9042e22dc08b80e701ca043411c40e58ad60324066829d08360c32053c0a300ca009c5269167042e51e46fe40a3804e028c52688ad1b4e0e9401340a3804e22b4053827a80cb009c456836300ca293400c905b04f500662df8a4d01b247141818297003203942064065915a01940518da680cb0d8c01380d900ca028c08883028147029c0134065881e009e0028065014604dc6818115062234a40138dfd1c0a0b7c70680ff07ae37a2013c065014604dc08a83111a5204d43ae90230b4e17cc10280272eb2044c7a492c503de1f940818091094e2b8c06f812b059504d646787e70f9e001406b8667004e00dc02c80a3026e01941eb81351a06001434d8d35058a2ff42c68649055d04de05180650d1a019405183d7026e01940518d29038204f46ed8027006e01640c992c50fce1f3c04482e305de1434051800507ee199c06b413d826e01940518d29027a3c8209bc065014634a409e81451bfa009c03280a3028a0f5c694834b026e37a20a2c027025e01940518d29027a001434d8819059e0784bac811317ca3d44a7582c4822b0454411413d80ca459c051413583260ff41774103844e4ada051c13501460194013800525d207e46fd82390696465409b87eb032221042f99115020504d60328027027a4ba411b80410a3e043414e9313026a02d209ec027006e0164032856b014604f417792c50a1a1f94606880525be0644102841b078104f697481f88147019401380a3022e03847ff833a822f457418f80c88147028c03292e902220644002885300ca009c167830e82230d8c17940e1a5d208e2051c0650146001406c8369022e1dac070832100b20adc17d86a281c300140fa86a2814707dc002869b0d9a001c08884d5097e4872032c065014622b401380e125da01c2070c8ad00d20a2c03885b70ac609f4456827701c20b3c13d40e1915a037682d8070814701944568279044e4aec041807122a614540ca40658a3a048c03288ad069e04f4456834f000a0d14a1080dd0fd6230442088cd0f36001436880df094e434a032c51d02460014456834f028a1b440518e5300ca501407094c08147001401381230a3a0514456834f01b20d6c34d8227267e1f944188153023e2a54051933b2e7644bc53581931b4d054e456905b01d60f220a2c8ad069e04f673392f51cb244bc7324137825e198a091c6eb2aae5e5c2ae85332e0e5c94824806f00865e3c2f185af28e101be1f583ef0729010e0d8947507ba56d2015c5332aae) (q (ReplayFast.packedGroup 6 0x10d4020821d0052013c01f82a30fbe217c0f784510ed600bc035804507261ed2035c031007200bc14b806a809f00c401c802f052e013c035c1cd0705013e2538435048e010410e802900720a541c987b50f1a0cf2020c03906c600c413d81a5007e0ee40f7802f052a10d4123804116b201145b88b7304b20a8c54087df0fb60dec1c588210fea2da45a48b7707961722022c24706f20e3c9e48370808310d49258bc90c0100e601881a5077207bc14a8435048e032409484af005208745408459150900c6123905b004d00a601481f103de09ec954819e805300a40318101255200c41dc819f24120662014c297005e0a3c01480390ad20dc42b980bb0272002201cc383005d00c614a8435066a00a402085b92f3900a613d92090191009e00480b1005201c402582570b4e07e403294eb0ad602d41d98239004e0cc41078dfb006208dc61d835680630d1c05a84af0ad60194b3a9657107a0644048883126260c6416c800f15c606e2013c1f9005201c400480b100ca15ac02582570b4e54fca7492e7004d00a60188237006a07e401c81ed11c61f6c0c982570b4e1fd401480d329ea0644007812b0fba204c3ef87bf0be6011405a831d08320772022c2071e564da201cc25b037100c600480b104ae07e404481b9015e01940808239008a01ac05c834700721f7c42087bf06320a1417a803102b206440ad81e30356083c02782e3062502be05a81f100ca040411c818b257a4cda044c00901620efc01d81f903da01940808239001202c402282570b4e083c9a587df0fb61efc3fa83531fb60ed4b054039834e4fbc061819103e202bc05a4009852a07e401c823904b606e4004807103da0362004c25b0372002401c8239007e019404480d7046d02269728833103a0a54176818f26aa1b34368863703a2083a01cc00900ca040411b803903c206440b687bf0fbe02240dc80cf018201c2044c1e1032205b43df87df00ca040411b800903f2022403881ed11c507860328101046e00e400482570b4e07e412d81b90326078495587f70fba0224471807084b716ec12b416d82da5d4c0dc416d80ca040411b80390012095c2d381f9011201c40f680c50fb61fd4014812b040e5d449b4408982da0192004c065001208e40808237016a095c2d381f9011201c4a4a87df0f7e0b040dc93710317106496d82b0811301940048239020208dc05a82570b4e07e407d88b704b606e410f81ef0772064c06987f90fe21efc7e29741118e0642004c257001216ec0dc400b906e20ec16d4009816a07e414a82570b4e07bc005818b00120364038400980ca169c004914b046d002e05a83b903de034cb6487f880130ee40f7803f05da064c00480d3053e1fdc00587d10111095e0fc8265037209a412b826c8013064c40f88210fee1f4cbb58009054d09b6020800100e208e411b8193016a12bc5ff826c84af07e4000807104d202d412b832301624944136d0230321095e000807104ae09b40c8856b274d09b6000807104ae096c13281b904d202d402082370366107483589b10a7e113c0584269800201c410d942e84cb07e4132826d04720d5c000910b00e10996000807104ae22da12dc065216e00540ff425780ca03ec0d4c00100e105ee591911d164900060bd82390352076c1a3800083b71a6c13440018002083a0d4c17b0472010411b8035045608c41a38001041e42b485083cf2bba1f7c59690830f7e17a42f58fd5266e1c74314843b11c9000600081f9008208dc01a9431251202d40ef81fb018a0afc0c841819f8a17b4ad38011030100060bd82390002078c0d4819082f7010411b803502f606440ed97d303f1076e0bd819100ca04140ed80b503d6430c3eb8fc500ca569c8468011120a07fc1b08d7083b70194082817b0322010411b8035099217b410981d3023a40440dc41d3817e23dc924417b82f65a5c10741a983e20aac05a417b817a019402d81f9034e0ef4032404f841e0d1c027836c8003000410781a70352160a027c655095e074c05a4001808208dc47187db0f9e091c05e8363025200d403280010372064c02793c903fe017c04482e303b62d941b2817a83b701949e481ff0fba204c3eb825b04ca18347f8404f808208dc00081b90326238c3ed87cf0fbe1efc1a0804f06821a6c1b1826902f7010411b82ed05d20bc447187df108200040dc88c121061f6c1b984ab045608c41d48fd52a9a1c7431481db0c8205ec7ce404f806a3eb40444001808208dc12b804f01620bb434d800115ea09b654c80b484af010411b88e30fbe1efc7ed8041046e238c3ef8841051202c40d5c3631bf6593c1d1835c800b00140d54255800a0af2129c005073909460028ce0849f001470e424b800a3702124c00504d909060028ecc844f001475f4221800a3aaa104c0051b6d080e0028cd283ef001466b41f5800a3a320f2c005198507560028e84839f001474b41c5800a3a4a0e1c0051b6105ce0028172837f001466241af800a3a420d1c0051d5906860028db8833b00146364195800a3ac20a9c0051d5d052e0028db4829300147414145800a36ca0a0c0051d4104f60028ea4826f00146cc4135800a3882093c0051c49046e0028e8880c300140304119800a38aa08bc0051d81015e0028056822b00146dd4111800a3ae2087c0051d7504360028ec88207) (ReplayFast.packedGroup 6 0x553a033c0a100ce0144a1840a1816e026c048807d00a25bcc18881031012070a04dcd2500f9021e526807d8056009401780950ac602dc13d80c904c600c403381db00a24e4c0b0807d034a302c0f3802d09b61f5c0a7895b0ed65aac0c080b480fb02542b1803100ce0a5c14780512dc6465c800875b029901462db8094805700ac05b975f04f600c40338237020a1354976816100fa00acbaf803100ce08dc9768051010a0d0404389730169021e0b0803100ce0a3c05b827b025a02a455880a080a300ac028803100ce08dc97684d502c25c5c0188067020a02dc13d807da792053c26d8c0b20220692028c0a3005700bc374802b00ce036c04a402b805e1ba41238095149a00acbac403d831210ca012c02500ce01440184025804a00f40509205012900f6028828f00620a5c033824d00a20a5c147899700a202d405b827b0062019c01e8297051e077c0fd820d018a05840d287db07721fd4114809a80a30254066836300fa01440ce8139019a194c04340cd8db614cc03d8025804a025205bc095016e311c0338d29006102de05b802f80c600ba065c0350129002e092800b024102de0578005049500969768025016e0e641044025804a02de2b88106804b070c9148025149a1c34081814b03ce4822051c5710212432204ac2370aba4d4c08a407387de01cc078407b8abe30a42c88005023d019e6f480cd028a01562b890fc8087010c02880952ebe07da021c085008615c4863404380860d8c1f183e506be1c243d0808507b2037c045806709ae1e3c1cd825080870f8c38487a1010a1c3c1f383ad036a0154aab942d037e09140f285d101c207a416483fb01bd00fe002800914ce48a40134009856648a401392290162002401f801b0772112c108915d26f6028c1448fdb1066207414f82ed052e0b82004c00903360a0410882e08013006c225807b016e0cac123800900fe010c0e640b7801202b40ab820b033101ee00d844b048e10d42b680d3001201fc0218363095e02dc068807b053644943c680d701962c84594843f02f61c1c96540d7872e1a5432281d880f702dc00d8009095e0d8c225824701a60ad406b80cb1632105403d8b4c81af0d8c1238b25082a2f1403dc2ed00f5034e00481930611034600d84af06c6112c21a82b508b20f341ee83db06b20d1c0c240b780360024257844b086a02dc0688b4f08b21f0c5538a7105da064c04740d18f1a006c257844b086a03440b3900309360d1c56640d180120d8c03f8247086a251c3c680d72006135c06983dd2cee034206bc247001201fc21a8363128e124c24a80d301a3034455183671591034e36c84c281a3034421f8ab306ce2b5a068c163154902de21a8abb0f1a1164464842680f7023c2f0816a808705a403d8281052e082c69c401b80361c1437c87090e0e1c04002856d016e17c43c083750ae202d410d8602803700142b680b701a202d41998a4902ca0a94a75821b0f32006c06985490a96561c021841081a7034405a833302ca005c002821b29d6292418080b50f32034c35480d708fa11ec399840b07a5035ea828433093a03d2069c0b50f321042068c2e70009033e9d587a1094603ca021c2ff01d2075a006c0f100e608fc0ba40058186459c002400b8202018a002c0050086030c00591db0229002e0058005018600348af8a4903fa033c09e81172be2073a067ca4d01850036006800b000a030c2b091db0db60aa40ca92e505da20cc40e90492f824d52006c00505ae030a005c0c30016068c00282d68017030c36d800b040605e2005c00b02820a54002804304121d7406781d504a6082c0f7800d0389033e002953e8017001402182090186044c4ed800b293e043a005c0c322be07543ae856109b6017c23281c52352006c143400581860fd406184030186001419883d4800b00140618203012a034406585610d5e4a0a002c0050666030c8ed811517ba045c09e800b238d001606880cb0186033c8ed800481a35d6406140cf815e030e974806481775bf405a40afa2ce34a408886d1015e086c10882051a52073c09e9657022d02be69480af22ce065408894eb06721b4408b813d017607bc12a8b03023502ee8b3835b068e1b945b640afa2ce02bc69481110b320452057c68d00c5010e9538062804b0094386804281230094021912f024d022629b806f8dca0062035c55d0bfe11ac1a6404f8aba5d64824978f04e645fa021c025009e093c07f8089026e010c09a8127035a166408c404f8112010c1d380248087010c035824e808702240128127149a149c02782470dd228cc03780432f1e54d47eb4089804a049c0278089058604d2044c025024e149c2ad908b0c6e03fc044826b02310226918812680d75c1c012404f824e00942b790fc806300c4022827b048e009c02780c30fae3f1400480b50b6e580454c82a0809f091c01380090c8602d2022c247004e16dc123970f004d0026123802700620024c0080a0808356e406840398b6e009a014d31b004d0026014824726360022014c031007203242578029034a0ee40f782470082127c0b04041840a17cc8608008807300a42b58031034a00bc21a824701f600e4020841f0ae60dc2020c02f01f60ae41dc802f017210d412383710ae60ca456c4039834a0a5421a82d32dfa0582014c031034a0ee413d8039048e))) (q (ReplayFast.packedGroup 6 0x41400c90b7043e4f241a08015003a02d40198003004a0d4409987df0f7e471c0b583f9032100ce0028013020a00641b1801f0101009600a801d02ee000c1c4401980264e3c00286e7004a00640098105002a00740b782610bda0c14b8980b503d605c40e340258032004c00e8025271e05ba012c0050202003c012805f09b6006400a85ed006604b405a4033800a04040078015006a0a2401981c7218a20e43e080c503764dc2019c0050026041436e84e90305009600c825f03fe00740af936f062e02ec0a8401986c6007c00a801d0032136c0ff931b042a054445c90c50059006600e8019004a0644bff816a804b001400980150202003c01a85ed004a02c40558c0b03d606e460e80b4804b005429691532636302c0474019802a007400c815f03fe302c2968ff502a1006600a8363003e007400c802d0fbe420c60582150321006600282950026041400c8c1103710066009801d0032031c0bb401986c6007c84688b10429004e0028015003a00940e080190202003c85687df0fae1efc846845f2b4e004c01383190682463410f88e10fb2066a012c0050032005405e801d00b6009401c803f006605ba01fc653171d00e600c8026806700140198014804b001400a8019004a00ce0808c4d001d007e021822c802b0014baf86e7000a007c00a90b1000a03ec9f480b5009201340dc8033003a0642019c41d0bda598c405878b0f7e0c74009853a805710742f6831b106a1e2c0e481e90371005600280fb002a00742b980e306c608b403b8078802b001407d844f000a03ec00e80271fe60c9c05a801508be057c9288146804b001400e8058803f01c4002802b02620094019819f003a09dc1b1822d0202003c00585b70ac601a401c917f2182007c0c640398b6e017c26d8213016a119421580828067031c0384025804a00ae0028033020a00ac1c24033800a15cc03b8aa101c642dc002802b070a01a41b1822d04665d22015c6dd000a00e42a585490202003c01f80330262017c26d801d04ee00acab880b524ca3e6c192820d010611940cf4039800a15a4015810509aa5f3c067879f005d00ce002856906c600ac116857300ee242411a84cf2f9e00be00587a10ebe0272015c363007e09e400e827700d208b40db8d21016a4944041402586ee001200ec005003a041411781fb2345007600c802704fe00142db8363045a04042d686e70a5a00742ed85e502fe06c41ee83db06a900862db85630bf90076002801500810066baf800480230014624800e801702e4002c011000a002c2dd855d149a14cc00e8019019643d414986e52f1e15342b7917f0116176c0aa815d03be1dac45480bf0e161f7c04990832db1007600580050b7614cc21780430b06002c0028a4d04810046002800b0b761574048821722fe4122002c01d000a002c2ae801101ba02cc8978d290b6e149c0738091288218dc57c86570c8e08848a692d1275d0046010801d000a002c2ae8043225e34a42db8527011a0244a20863715f2195c323914d0bfa1dac0088149027607d2008c5b7001615742fe876b15f2149ca2086371a520244897800f032600440128143027635d2012c0eb02a6354c0994011801643040ef85b70aba17f4897806b040e11cc01280112f8a06ba012c5b715f2002c29394410c6e34a4048800f004a047c2c886cd210a482411340258016149c2db94410c6e34a404880350dd2238c3ef88210f7e4d54bb891c68043416c002401d801600142db804e802316dc005912f01ca4edcaab4005800a0044012800a800b0044005811b027a0014048801d048200844eb800f11c6002c4eb9793001e1b6c0fb83a10fb61f3c3eb886d00160434299805f0222065417682c7054d008608e81f32ab2045a00ec11b00220014048813d0222002c68086d10076002c2ae800f215a42843ef876b0f7e55740e792eb181500160058005015e090200cc0890015004600580110482091c00c86db0a66048c03d40198482002c29a86df00310046123800b0a6602bc008801d0b22048c08f401d8dca002a008c06f0017019400e80b50b6e158c005939302e600bc0618091006a07ac06287d71f8a17b4ad3801121c1007600585630066092454b82250f0a1c2c31a400b801602d401097f90039002e0618091001605cc02b81f1005e00d4be8400b80ae030c04881f1001600bc01a85f3018a1f5c0158061032600e4028817d02fe57fc90d82c880a323c43fd80512bfe299490d861914ed014610f8187060e1824539403980ae00bc0618091006a002c0f8802b00c2064c06287d7007223c43fd8051043e090c18384a50c1629da028c057018602440f8802f006a002c0158057005e01840c980c3001600e4532860d14e900e6010801d00c601740d8402b90ce42e496d8201030e486c0e98a890c2a2a42010c02b004200e42f997ef004d00e602b80c3012200e405a802f292a1f5c7e2966702e500e601580210f3215a401c80c30016015c0178091006a05cc11e941b0446078c0978a790432018201cc0392a7100ae0618091005e00d406087df21063f5431b948d00c90096b83813c801f026c03381a1016e0244007810302661f7c841809501360094125802b041201f40288529272223b2007c07d0aba026c03381a1016e02440289295038606f42f6841d010e014c0e580cb001e) (q (ReplayFast.packedGroup 5 0x600680010012091c001800b00a500060148247001e5d6401380110a5a16dc2b193650002002412380030bb651942f2817f0b42015401084130f2202d4021964a8023000c28a805d171d003e001800a80130144001800b002200c402b803500760304001800b0022015c0188035007600fc0238563005a00a43ef800f09de454c31b9613013d000e36c801d00125dcc00484cd0006005404f832f0031005600480291a7209c421a801b04f21e649048049004e0a641554003801212f42668435003600c402995590032119c7cd8549002a000c02c807a803300243cc95bf0042009a004c01d0ad20004004878d09321eac045802f0c220134ab9400b804a01a401980270016012c030400b807a009c0338191010600fc01b803900520004058828905da01040ff8019003e0194031806f0682087c8e3802b106620dc05a856b04262074458883b00160a7c1b783b5094e424423c4041851200f40138067032204bc01f80370052136c02f87bb10664b92019c069008a009401491cf0082027c02785990065013e8e7804e80d30114012820f00ee0972022c0250089017603a8675000d015e018827880ab01fc0d8405380fe0172007c52f001d01461c6800e808f011c00740338066003a027d22900f1012600080a4808348a403e403f875e009a01ec001037100d6000819a805b00c412e4025804a5d62014c029002600f4028802d25da013a016c029002600b402b92b9005100b60148013007a014403b80350052004c34d81b30002014c60588e1005a136c10f87df008223040348341000e145c36696af00e900f601480130002014c0188193006e158c97480350b6e00f49b2852d007e050c05a82072fa6013a01ec0130ac64ba4018807f048e16dc01a805d0002014c0f68031006e4d8c0e94029801a015200ec01d013100362ae8004800300a498d800100920182000c0710b760002002c01d2091000e001800d0009002e005803c8107000c0ed40818302001203ec00302160012003c003000d01ee077800480f3000c1be4077988e001203ac097000901ce926800480df2a84002406dadb60012035d683000901a68c6800480cf43dc0024065a7920012031d0b700090186858800480bb000c094405b81da001202cc0750009015e001823a80ab000c11c405380060662028c003032d013e0018156809b000c19a404380060cfa020c00301a900fe00180ac807303e40024035800601b2019c0f70009009607e8004803f15cc002401d8ae2001200cc07700090056002800300e5004e02a80048007004cb8380050026041400c857301c601dc11a95b906c6007c16680050026) (ReplayFast.packedGroup 3 0x2948d0c6e003c0098009000200a4001800704ba04fc13c4007800a16dc2b1852d09da005c00985e5085e523432b864726ca003c00194312b2a001c05a8043010a0e5c8a6827304ce09d4010805b248a0dfa002c0090052000c00580050a7a15742b5800d004e083c0d490ad00d601b404185f90fbe008c420807306820dcc253921b0f5d001600585f30052000c0028027041e00f403383872aba01c405a876b03e60ea2006c55d0ad601c2005c00b0aba15ac006400b80060014005800d8006083c0c885ed010608c401e822b001200a403890ad023a302c60a813f07521f5c26f84dd0ea21c74053808111c9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39109 : (runProg 6 (evenMask 217) (s39109,get4 s39109 0) p39109).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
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
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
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
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4323 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  intro h8 h21 h22 h34 h38 h46 h47 h52 h55 h85 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u39 := (R u55 (R u47 (R u37 Z1972 37) 47) 55)
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u53 := (R u55 (R u37 (R u21 Z2716 21) 37) 55)
  have u119 := (R u55 Z2806 55)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s39109 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3437,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u110 Z704 110),Z4496,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨(R u27 Z1400 27),Z5417,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R u110 Z2378 110) u112 112),Z6821,(R (R u110 Z2378 110) u112 112),(R (R u110 Z2378 110) u112 112)⟩⟩,⟨⟨Z149,Z3663,Z149,Z149⟩,⟨(R Z828 u112 112),(R Z4755 u8 8),(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1553,(R Z5990 u34 34),Z1553,Z1553⟩,⟨(R u116 Z2685 116),Z7037,(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z385,(R Z3987 u8 8),Z385,Z385⟩,⟨(R u116 Z1025 116),(R (R Z4876 u8 8) u112 112),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1799,Z6222,Z1799,Z1799⟩,⟨(R u121 Z2935 121),Z7245,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4228 u112 112),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1233,Z5146,Z1233,Z1233⟩,⟨(R (R (R Z2035 u8 8) u38 38) u39 39),(R Z6537 u34 34),(R (R (R Z2035 u8 8) u38 38) u39 39),(R (R (R Z2035 u8 8) u38 38) u39 39)⟩,⟨(R u110 Z3192 110),Z7634,(R u110 Z3192 110),(R u110 Z3192 110)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3495,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z726,(R Z4580 u124 124),Z726,Z726⟩,⟨(R u21 Z1461 21),(R Z5460 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u47 (R Z2407 u39 39) 47),Z6889,(R u47 (R Z2407 u39 39) 47),(R u47 (R Z2407 u39 39) 47)⟩⟩,⟨⟨Z180,Z3763,Z180,Z180⟩,⟨(R Z905 u22 22),(R Z4785 u8 8),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u91 Z1596 91),Z6040,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u53 53),Z7070,(R (R (R Z2776 u22 22) u38 38) u53 53),(R (R (R Z2776 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z401,(R (R Z4024 u8 8) u112 112),Z401,Z401⟩,⟨Z1132,(R Z4953 u22 22),Z1132,Z1132⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6263,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u57 Z2953 57),(R Z7333 u34 34),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z603,(R Z4304 u124 124),Z603,Z603⟩,⟨Z1253,(R Z5212 u22 22),Z1253,Z1253⟩,⟨(R u121 Z2102 121),Z6717,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z3263 u111 111) u119 119),(R Z7738 u34 34),(R (R Z3263 u111 111) u119 119),(R (R Z3263 u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z774 u111 111),Z4678,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1510,Z5528,Z1510,Z1510⟩,⟨(R (R Z2565 u34 34) u52 52),Z6920,(R (R Z2565 u34 34) u52 52),(R (R Z2565 u34 34) u52 52)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3824,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z932,(R (R Z4807 u8 8) u22 22),Z932,Z932⟩,⟨(R u128 Z1641 128),Z6092,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u55 Z2815 55),(R Z7118 u34 34),(R u55 Z2815 55),(R u55 Z2815 55)⟩⟩,⟨⟨Z459,Z4108,Z459,Z459⟩,⟨Z1148,Z5069,Z1148,Z1148⟩,⟨(R u101 Z1891 101),Z6354,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7402,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z634,(R Z4354 u22 22),Z634,Z634⟩,⟨Z1344,(R Z5314 u22 22),Z1344,Z1344⟩,⟨(R u108 Z2159 108),Z6745,(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3613,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z801 u8 8),(R Z4728 u124 124),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1537,(R Z5819 u112 112),Z1537,Z1537⟩,⟨Z2586,Z6956,Z2586,Z2586⟩⟩,⟨⟨(R (R Z326 u5 5) u39 39),Z3866,(R (R Z326 u5 5) u39 39),(R (R Z326 u5 5) u39 39)⟩,⟨Z985,(R Z4834 u8 8),Z985,Z985⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6158,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u128 Z2900 128),(R Z7192 u34 34),(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨Z498,Z4156,Z498,Z498⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z5095 u22 22) u112 112),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u101 Z1935 101),Z6462,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨(R u121 Z3143 121),Z7458,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z672,Z4420,Z672,Z672⟩,⟨(R u91 Z1382 91),(R Z5349 u124 124),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u108 Z2273 108) u124 124),Z6776,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3446,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z708,Z4524,Z708,Z708⟩,⟨(R u27 Z1404 27),(R Z5427 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u47 Z2383 47),Z6831,(R u47 Z2383 47),(R u47 Z2383 47)⟩⟩,⟨⟨(R Z162 u8 8),Z3689,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),(R Z4760 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u27 Z1560 27),Z5994,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z7043 u34 34),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z389,(R Z3994 u8 8),Z389,Z389⟩,⟨(R u116 Z1030 116),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1815,Z6238,Z1815,Z1815⟩,⟨(R u121 Z2941 121),Z7257,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4252,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1238,(R Z5169 u124 124),Z1238,Z1238⟩,⟨(R Z2058 u112 112),(R Z6557 u34 34),(R Z2058 u112 112),(R Z2058 u112 112)⟩,⟨(R u128 (R u110 Z3196 110) 128),(R Z7644 u34 34),(R u128 (R u110 Z3196 110) 128),(R u128 (R u110 Z3196 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3512,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u47 Z737 47),(R Z4624 u112 112),(R u47 Z737 47),(R u47 Z737 47)⟩,⟨Z1483,(R (R Z5481 u22 22) u112 112),Z1483,Z1483⟩,⟨(R u57 Z2490 57),Z6893,(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z186,Z3780,Z186,Z186⟩,⟨Z910,(R Z4789 u8 8),Z910,Z910⟩,⟨Z1609,Z6054,Z1609,Z1609⟩,⟨Z2781,Z7074,Z2781,Z2781⟩⟩,⟨⟨Z405,(R Z4034 u8 8),Z405,Z405⟩,⟨Z1136,(R Z4964 u22 22),Z1136,Z1136⟩,⟨(R u116 Z1856 116),Z6294,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2977 121),(R Z7343 u34 34),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z608,(R Z4314 u22 22),Z608,Z608⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z5219 u22 22) u124 124),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R (R Z2139 u34 34) u44 44) u46 46),Z6722,(R (R (R Z2139 u34 34) u44 44) u46 46),(R (R (R Z2139 u34 34) u44 44) u46 46)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3568,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z780,Z4686,Z780,Z780⟩,⟨Z1519,(R Z5591 u112 112),Z1519,Z1519⟩,⟨(R u116 Z2571 116),Z6929,(R u116 Z2571 116),(R u116 Z2571 116)⟩⟩,⟨⟨Z285,Z3833,Z285,Z285⟩,⟨Z936,(R Z4813 u8 8),Z936,Z936⟩,⟨Z1646,Z6110,Z1646,Z1646⟩,⟨(R u55 (R (R Z2830 u39 39) u53 53) 55),(R Z7128 u34 34),(R u55 (R (R Z2830 u39 39) u53 53) 55),(R u55 (R (R Z2830 u39 39) u53 53) 55)⟩⟩,⟨⟨Z480,Z4126,Z480,Z480⟩,⟨(R u55 Z1155 55),Z5075,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u101 Z1895 101),(R Z6363 u34 34),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z7424 u34 34),(R (R (R Z3077 u44 44) u52 52) u64 64),(R (R (R Z3077 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4364 u22 22),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1350,(R Z5323 u22 22),Z1350,Z1350⟩,⟨(R u47 Z2188 47),Z6753,(R u47 Z2188 47),(R u47 Z2188 47)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z805,(R (R Z4736 u8 8) u22 22),Z805,Z805⟩,⟨Z1541,Z5954,Z1541,Z1541⟩,⟨(R u55 Z2606 55),Z6974,(R u55 Z2606 55),(R u55 Z2606 55)⟩⟩,⟨⟨Z335,Z3875,Z335,Z335⟩,⟨Z995,(R Z4845 u8 8),Z995,Z995⟩,⟨Z1758,Z6174,Z1758,Z1758⟩,⟨(R u116 Z2904 116),Z7203,(R u116 Z2904 116),(R u116 Z2904 116)⟩⟩,⟨⟨Z504,Z4168,Z504,Z504⟩,⟨Z1210,Z5102,Z1210,Z1210⟩,⟨(R u110 (R u101 Z1939 101) 110),(R Z6494 u34 34),(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨Z3155,Z7504,Z3155,Z3155⟩⟩,⟨⟨Z677,(R Z4444 u112 112),Z677,Z677⟩,⟨(R u91 Z1387 91),(R Z5360 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u47 (R u37 Z2287 37) 47),(R Z6783 u34 34),(R u47 (R u37 Z2287 37) 47),(R u47 (R u37 Z2287 37) 47)⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3470,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u110 Z712 110),Z4540,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u91 Z1425 91),(R (R Z5436 u22 22) u112 112),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u47 Z2389 47),(R Z6845 u34 34),(R u47 Z2389 47),(R u47 Z2389 47)⟩⟩,⟨⟨(R Z167 u8 8),Z3694,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u65 Z866 65),(R Z4767 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1572 27),Z6000,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R u116 Z2698 116) u124 124),Z7054,(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z393,(R Z4000 u8 8),Z393,Z393⟩,⟨(R u116 Z1034 116),(R Z4899 u8 8),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),Z6250,(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨(R u121 Z2945 121),Z7295,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z570,Z4272,Z570,Z570⟩,⟨Z1242,(R Z5177 u112 112),Z1242,Z1242⟩,⟨(R Z2062 u112 112),Z6570,(R Z2062 u112 112),(R Z2062 u112 112)⟩,⟨(R u128 (R u110 Z3200 110) 128),Z7664,(R u128 (R u110 Z3200 110) 128),(R u128 (R u110 Z3200 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z753,Z4648,Z753,Z753⟩,⟨(R Z1498 u85 85),(R (R (R Z5491 u22 22) u112 112) u124 124),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u121 Z2525 121),Z6905,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨Z191,Z3810,Z191,Z191⟩,⟨Z920,(R (R Z4796 u8 8) u124 124),Z920,Z920⟩,⟨Z1623,(R Z6062 u34 34),Z1623,Z1623⟩,⟨Z2800,(R Z7085 u34 34),Z2800,Z2800⟩⟩,⟨⟨(R u1 Z415 1),(R Z4044 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1140,(R Z5038 u112 112),Z1140,Z1140⟩,⟨(R u116 Z1860 116),(R Z6310 u34 34),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2981 121),(R Z7354 u34 34),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z612,(R Z4323 u22 22),Z612,Z612⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5231,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2145 108),Z6732,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 (R Z3314 u112 112) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3577,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z787,Z4696,Z787,Z787⟩,⟨(R Z1526 u22 22),(R Z5656 u112 112),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u116 Z2578 116),(R Z6936 u34 34),(R u116 Z2578 116),(R u116 Z2578 116)⟩⟩,⟨⟨Z295,Z3854,Z295,Z295⟩,⟨(R u91 Z964 91),(R (R Z4819 u8 8) u112 112),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u128 Z1650 128),Z6122,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u55 Z2863 55),Z7149,(R u55 Z2863 55),(R u55 Z2863 55)⟩⟩,⟨⟨Z484,Z4134,Z484,Z484⟩,⟨(R u55 Z1167 55),Z5080,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u101 Z1899 101),Z6390,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z3112 57),(R Z7434 u34 34),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z656,Z4384,Z656,Z656⟩,⟨Z1356,Z5328,Z1356,Z1356⟩,⟨(R Z2222 u111 111),Z6761,(R Z2222 u111 111),(R Z2222 u111 111)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3645,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z811,(R Z4740 u8 8),Z811,Z811⟩,⟨Z1545,Z5966,Z1545,Z1545⟩,⟨(R u116 Z2630 116),Z6984,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨Z349,(R Z3975 u8 8),Z349,Z349⟩,⟨Z1006,(R Z4855 u8 8),Z1006,Z1006⟩,⟨Z1762,Z6188,Z1762,Z1762⟩,⟨(R u57 Z2923 57),Z7227,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z509,(R Z4178 u124 124),Z509,Z509⟩,⟨(R (R Z1224 u8 8) u22 22),Z5116,(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R u101 Z1988 101),Z6502,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7519,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z685,Z4456,Z685,Z685⟩,⟨(R u91 Z1391 91),(R Z5370 u124 124),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6794,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u110 Z716 110),(R Z4564 u112 112),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1447,(R (R Z5447 u22 22) u112 112),Z1447,Z1447⟩,⟨(R u47 Z2398 47),Z6884,(R u47 Z2398 47),(R u47 Z2398 47)⟩⟩,⟨⟨Z175,Z3750,Z175,Z175⟩,⟨Z892,(R Z4776 u8 8),Z892,Z892⟩,⟨(R u91 Z1586 91),Z6032,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2748 u85 85) u119 119),Z7059,(R (R Z2748 u85 85) u119 119),(R (R Z2748 u85 85) u119 119)⟩⟩,⟨⟨Z397,(R Z4012 u8 8),Z397,Z397⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),Z4910,(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53)⟩,⟨Z1848,(R Z6255 u34 34),Z1848,Z1848⟩,⟨(R u57 Z2949 57),Z7304,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z593,Z4296,Z593,Z593⟩,⟨Z1249,(R Z5205 u124 124),Z1249,Z1249⟩,⟨(R u57 Z2080 57),Z6713,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u110 Z3204 110),Z7697,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z764,(R Z4660 u112 112),Z764,Z764⟩,⟨Z1503,(R (R Z5507 u22 22) u124 124),Z1503,Z1503⟩,⟨Z2548,Z6909,Z2548,Z2548⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3817,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z927,(R (R Z4801 u8 8) u22 22),Z927,Z927⟩,⟨(R Z1631 u64 64),Z6068,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨Z2804,(R Z7108 u34 34),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z441 65),Z4084,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1144 u85 85),Z5061,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6318,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7374,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z622,(R (R Z4344 u22 22) u112 112),Z622,Z622⟩,⟨Z1324,Z5288,Z1324,Z1324⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6737,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z796,(R Z4712 u124 124),Z796,Z796⟩,⟨Z1533,(R Z5736 u112 112),Z1533,Z1533⟩,⟨(R u116 Z2582 116),Z6947,(R u116 Z2582 116),(R u116 Z2582 116)⟩⟩,⟨⟨Z300,Z3861,Z300,Z300⟩,⟨(R u91 Z977 91),(R Z4826 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1659,(R Z6132 u34 34),Z1659,Z1659⟩,⟨(R u128 (R u116 Z2896 116) 128),Z7180,(R u128 (R u116 Z2896 116) 128),(R u128 (R u116 Z2896 116) 128)⟩⟩,⟨⟨Z489,Z4148,Z489,Z489⟩,⟨(R (R Z1196 u85 85) u119 119),(R Z5089 u22 22),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u101 Z1904 101),(R Z6455 u34 34),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u121 Z3136 121),(R Z7444 u34 34),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z668,Z4404,Z668,Z668⟩,⟨(R u91 Z1378 91),Z5338,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2264 108),Z6768,(R u108 Z2264 108),(R u108 Z2264 108)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3653,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z820,(R Z4751 u8 8),Z820,Z820⟩,⟨Z1549,Z5982,Z1549,Z1549⟩,⟨(R u116 Z2677 116),(R Z6998 u34 34),(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z381,(R Z3980 u8 8),Z381,Z381⟩,⟨Z1018,(R Z4862 u8 8),Z1018,Z1018⟩,⟨(R Z1786 u39 39),Z6198,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u121 Z2931 121),Z7235,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4207,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1229,Z5127,Z1229,Z1229⟩,⟨Z2028,(R Z6533 u34 34),Z2028,Z2028⟩,⟨(R (R Z3184 u46 46) u64 64),Z7531,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z700,Z4472,Z700,Z700⟩,⟨(R u27 Z1396 27),(R (R Z5400 u112 112) u124 124),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u110 Z2372 110),Z6803,(R u110 Z2372 110),(R u110 Z2372 110)⟩,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3441,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z705,Z4500,Z705,Z705⟩,⟨(R u27 Z1401 27),(R Z5418 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R (R u110 Z2379 110) u112 112),Z6826,(R (R u110 Z2379 110) u112 112),(R (R u110 Z2379 110) u112 112)⟩⟩,⟨⟨Z150,Z3666,Z150,Z150⟩,⟨(R Z829 u112 112),(R Z4756 u8 8),(R Z829 u112 112),(R Z829 u112 112)⟩,⟨(R u27 Z1554 27),(R Z5991 u34 34),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u116 Z2686 116),Z7039,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z386,(R Z3988 u8 8),Z386,Z386⟩,⟨Z1027,(R Z4882 u8 8),Z1027,Z1027⟩,⟨Z1812,Z6224,Z1812,Z1812⟩,⟨(R u121 Z2938 121),(R Z7248 u34 34),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4230,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1235,(R Z5162 u124 124),Z1235,Z1235⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6538 u34 34),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z3193,Z7635,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3496,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u47 Z728 47),Z4584,(R u47 Z728 47),(R u47 Z728 47)⟩,⟨(R u21 Z1467 21),(R Z5462 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u47 Z2444 47),Z6890,(R u47 Z2444 47),(R u47 Z2444 47)⟩⟩,⟨⟨Z181,Z3775,Z181,Z181⟩,⟨(R Z906 u22 22),(R Z4786 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u91 Z1597 91),Z6042,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u53 53),Z7071,(R (R (R Z2777 u22 22) u38 38) u53 53),(R (R (R Z2777 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z402,(R Z4026 u8 8),Z402,Z402⟩,⟨Z1133,(R Z4954 u22 22),Z1133,Z1133⟩,⟨(R u108 Z1853 108),Z6264,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u57 Z2954 57),Z7334,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z604 108),Z4307,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1254,(R Z5214 u22 22),Z1254,Z1254⟩,⟨(R u121 Z2106 121),Z6719,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u128 Z3292 128),(R Z7745 u34 34),(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z775 u111 111),Z4680,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1512,Z5536,Z1512,Z1512⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z6922 u34 34),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3825,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z933,(R (R Z4809 u8 8) u22 22),Z933,Z933⟩,⟨(R u128 Z1642 128),Z6102,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u55 Z2824 55),Z7119,(R u55 Z2824 55),(R u55 Z2824 55)⟩⟩,⟨⟨Z462,Z4122,Z462,Z462⟩,⟨(R u21 Z1150 21),(R Z5070 u124 124),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1892 101),Z6358,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7403,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z637,(R Z4355 u22 22),Z637,Z637⟩,⟨Z1345,(R Z5315 u22 22),Z1345,Z1345⟩,⟨(R u110 Z2160 110),Z6748,(R u110 Z2160 110),(R u110 Z2160 110)⟩,Z3331⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3614,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z802 u8 8),(R Z4733 u8 8),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1538,(R Z5849 u112 112),Z1538,Z1538⟩,⟨Z2587,Z6971,Z2587,Z2587⟩⟩,⟨⟨Z331,Z3868,Z331,Z331⟩,⟨Z989,(R Z4836 u8 8),Z989,Z989⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6160,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2901,Z7193,Z2901,Z2901⟩⟩,⟨⟨Z499,Z4160,Z499,Z499⟩,⟨Z1201,(R Z5098 u22 22),Z1201,Z1201⟩,⟨(R u110 (R u101 Z1936 101) 110),Z6464,(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u121 Z3144 121),Z7465,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z673,Z4424,Z673,Z673⟩,⟨(R u91 Z1383 91),Z5350,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R (R (R u108 Z2274 108) u112 112) u124 124),Z6779,(R (R (R u108 Z2274 108) u112 112) u124 124),(R (R (R u108 Z2274 108) u112 112) u124 124)⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3447,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z709,(R Z4528 u112 112),Z709,Z709⟩,⟨(R u91 Z1421 91),(R Z5431 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u47 Z2385 47),Z6836,(R u47 Z2385 47),(R u47 Z2385 47)⟩⟩,⟨⟨(R Z163 u8 8),Z3690,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z4761 u8 8) u112 112),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u27 Z1564 27),Z5995,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R u116 Z2695 116) u124 124),Z7045,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z390,(R Z3996 u8 8),Z390,Z390⟩,⟨(R u116 Z1031 116),(R (R Z4887 u8 8) u112 112),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1817,Z6240,Z1817,Z1817⟩,⟨(R u121 Z2942 121),Z7262,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z565,(R Z4256 u22 22),Z565,Z565⟩,⟨Z1239,Z5171,Z1239,Z1239⟩,⟨(R Z2059 u112 112),(R Z6558 u34 34),(R Z2059 u112 112),(R Z2059 u112 112)⟩,⟨(R u128 Z3197 128),(R Z7649 u34 34),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3514,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u47 Z739 47),Z4626,(R u47 Z739 47),(R u47 Z739 47)⟩,⟨(R Z1494 u85 85),(R Z5487 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u57 Z2497 57),Z6898,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨Z188,Z3784,Z188,Z188⟩,⟨Z911,(R (R Z4792 u8 8) u112 112),Z911,Z911⟩,⟨Z1614,Z6056,Z1614,Z1614⟩,⟨Z2790,Z7079,Z2790,Z2790⟩⟩,⟨⟨Z406,(R Z4035 u8 8),Z406,Z406⟩,⟨Z1137,Z4975,Z1137,Z1137⟩,⟨Z1857,Z6302,Z1857,Z1857⟩,⟨(R u121 Z2978 121),Z7345,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z609 108),(R Z4316 u22 22),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5221 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6723,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,(R u128 (R (R Z3311 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z781,Z4688,Z781,Z781⟩,⟨(R Z1521 u22 22),(R Z5601 u112 112),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2573,Z6932,Z2573,Z2573⟩⟩,⟨⟨Z287,Z3835,Z287,Z287⟩,⟨(R u27 Z941 27),(R Z4814 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1647 128),Z6112,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u55 (R Z2831 u39 39) 55),(R Z7129 u34 34),(R u55 (R Z2831 u39 39) 55),(R u55 (R Z2831 u39 39) 55)⟩⟩,⟨⟨Z481,Z4127,Z481,Z481⟩,⟨(R u55 Z1158 55),Z5076,(R u55 Z1158 55),(R u55 Z1158 55)⟩,⟨(R u101 Z1896 101),(R Z6364 u34 34),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z3105,Z7425,Z3105,Z3105⟩⟩,⟨⟨(R Z643 u5 5),(R Z4368 u22 22),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1351,(R (R Z5324 u22 22) u124 124),Z1351,Z1351⟩,⟨(R u108 Z2198 108),(R Z6754 u34 34),(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z806,(R Z4737 u8 8),Z806,Z806⟩,⟨Z1542,Z5958,Z1542,Z1542⟩,⟨(R u55 Z2613 55),Z6979,(R u55 Z2613 55),(R u55 Z2613 55)⟩⟩,⟨⟨Z343,Z3876,Z343,Z343⟩,⟨Z1000,(R Z4847 u8 8),Z1000,Z1000⟩,⟨Z1759,Z6176,Z1759,Z1759⟩,⟨(R u128 Z2905 128),(R Z7205 u34 34),(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨Z506,Z4172,Z506,Z506⟩,⟨Z1219,Z5104,Z1219,Z1219⟩,⟨(R u110 (R u101 Z1940 101) 110),(R Z6495 u34 34),(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨Z3158,Z7509,Z3158,Z3158⟩⟩,⟨⟨Z679,Z4446,Z679,Z679⟩,⟨(R u91 Z1388 91),Z5361,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u47 (R u37 Z2290 37) 47),Z6784,(R u47 (R u37 Z2290 37) 47),(R u47 (R u37 Z2290 37) 47)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3472,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u110 Z713 110),Z4548,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u91 Z1426 91),(R Z5439 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u47 Z2392 47),Z6848,(R u47 Z2392 47),(R u47 Z2392 47)⟩⟩,⟨⟨Z172,Z3696,Z172,Z172⟩,⟨(R Z878 u85 85),(R (R Z4769 u8 8) u22 22),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u91 Z1580 91),Z6018,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7056,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z394,(R Z4004 u8 8),Z394,Z394⟩,⟨(R u116 Z1035 116),Z4905,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),Z6252,(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨Z2946,(R Z7297 u34 34),Z2946,Z2946⟩⟩,⟨⟨Z576,Z4276,Z576,Z576⟩,⟨Z1243,(R Z5191 u124 124),Z1243,Z1243⟩,⟨(R Z2063 u112 112),Z6572,(R Z2063 u112 112),(R Z2063 u112 112)⟩,⟨(R u110 Z3201 110),(R Z7688 u34 34),(R u110 Z3201 110),(R u110 Z3201 110)⟩⟩⟩,⟨⟨⟨Z35,Z3521,Z35,Z35⟩,⟨Z755,(R Z4650 u112 112),Z755,Z755⟩,⟨(R Z1499 u85 85),(R (R Z5493 u22 22) u112 112),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u121 Z2529 121),Z6906,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z192,Z3811,Z192,Z192⟩,⟨Z921,(R Z4797 u8 8),Z921,Z921⟩,⟨Z1627,(R Z6063 u34 34),Z1627,Z1627⟩,⟨Z2801,Z7086,Z2801,Z2801⟩⟩,⟨⟨Z429,(R Z4048 u8 8),Z429,Z429⟩,⟨Z1141,Z5057,Z1141,Z1141⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z6311 u34 34),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u121 Z2982 121),(R Z7359 u34 34),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z618,(R Z4324 u22 22),Z618,Z618⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5235,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u110 Z2148 110),Z6733,(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3589,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z789,(R Z4700 u124 124),Z789,Z789⟩,⟨Z1527,(R Z5691 u112 112),Z1527,Z1527⟩,⟨(R u116 Z2579 116),Z6937,(R u116 Z2579 116),(R u116 Z2579 116)⟩⟩,⟨⟨Z296,Z3858,Z296,Z296⟩,⟨(R u91 Z967 91),(R Z4822 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1651 128),Z6124,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u55 Z2869 55),Z7174,(R u55 Z2869 55),(R u55 Z2869 55)⟩⟩,⟨⟨Z485,Z4136,Z485,Z485⟩,⟨Z1180,(R Z5081 u112 112),Z1180,Z1180⟩,⟨(R u101 Z1901 101),Z6450,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z3117 57),Z7435,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z660,Z4392,Z660,Z660⟩,⟨Z1357,Z5329,Z1357,Z1357⟩,⟨(R u108 Z2251 108),Z6764,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z814,(R Z4743 u8 8),Z814,Z814⟩,⟨Z1546,Z5968,Z1546,Z1546⟩,⟨(R Z2646 u119 119),Z6989,(R Z2646 u119 119),(R Z2646 u119 119)⟩⟩,⟨⟨Z350,(R Z3976 u8 8),Z350,Z350⟩,⟨(R Z1011 u52 52),(R (R Z4856 u8 8) u124 124),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1763,Z6190,Z1763,Z1763⟩,⟨(R u57 Z2924 57),(R Z7228 u34 34),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z510,(R Z4180 u124 124),Z510,Z510⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5120 u112 112),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R u101 Z1997 101),Z6504,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z3180 u64 64),(R Z7522 u34 34),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z688,(R Z4460 u124 124),Z688,Z688⟩,⟨(R u91 Z1392 91),Z5371,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),(R Z6796 u34 34),(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u110 Z717 110),Z4568,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨(R u21 Z1449 21),(R Z5450 u22 22),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u47 Z2401 47),Z6885,(R u47 Z2401 47),(R u47 Z2401 47)⟩⟩,⟨⟨Z176,Z3754,Z176,Z176⟩,⟨Z898,(R (R Z4777 u8 8) u112 112),Z898,Z898⟩,⟨(R u91 Z1590 91),Z6034,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,Z7060,Z2753,Z2753⟩⟩,⟨⟨Z398,(R Z4016 u8 8),Z398,Z398⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),Z4917,(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53)⟩,⟨(R u108 Z1849 108),(R Z6256 u34 34),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u57 Z2950 57),(R Z7310 u34 34),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4299,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1250,Z5206,Z1250,Z1250⟩,⟨(R u121 Z2093 121),Z6714,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3211,Z7702,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z771,(R (R Z4664 u112 112) u124 124),Z771,Z771⟩,⟨Z1504,Z5510,Z1504,Z1504⟩,⟨Z2559,Z6914,Z2559,Z2559⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3818,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z929,(R (R Z4802 u8 8) u22 22),Z929,Z929⟩,⟨(R Z1632 u64 64),Z6070,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨Z2805,Z7109,Z2805,Z2805⟩⟩,⟨⟨(R u65 Z443 65),(R Z4096 u112 112),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1145 u85 85),Z5063,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u53 53),Z6320,(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u53 53),(R (R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39) u53 53)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7399,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z624,(R Z4346 u22 22),Z624,Z624⟩,⟨Z1329,(R Z5294 u112 112),Z1329,Z1329⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z6738 u34 34),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3599,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z798 u8 8),Z4716,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1534,Z5749,Z1534,Z1534⟩,⟨(R u116 Z2583 116),(R Z6949 u34 34),(R u116 Z2583 116),(R u116 Z2583 116)⟩⟩,⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3862,(R (R (R Z322 u5 5) u8 8) u39 39),(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z979 91),(R Z4827 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6134,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2897 116),Z7185,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z492,Z4150,Z492,Z492⟩,⟨(R (R Z1197 u85 85) u119 119),(R Z5090 u22 22),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u101 Z1932 101),(R Z6456 u34 34),(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z3137 121),(R Z7445 u34 34),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z669,Z4406,Z669,Z669⟩,⟨(R u91 Z1379 91),Z5340,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R (R u108 Z2270 108) u112 112) u124 124),(R Z6769 u34 34),(R (R (R u108 Z2270 108) u112 112) u124 124),(R (R (R u108 Z2270 108) u112 112) u124 124)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z825 u112 112),(R Z4752 u8 8),(R Z825 u112 112),(R Z825 u112 112)⟩,⟨Z1550,Z5984,Z1550,Z1550⟩,⟨(R u116 Z2679 116),Z7001,(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z382,(R Z3982 u8 8),Z382,Z382⟩,⟨(R u116 Z1019 116),(R Z4863 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R Z1787 u39 39),Z6200,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u121 Z2932 121),(R Z7238 u34 34),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z534,Z4212,Z534,Z534⟩,⟨Z1230,(R Z5131 u112 112),Z1230,Z1230⟩,⟨(R (R Z2032 u38 38) u39 39),(R Z6534 u34 34),(R (R Z2032 u38 38) u39 39),(R (R Z2032 u38 38) u39 39)⟩,⟨(R u128 Z3186 128),Z7536,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨(R u110 Z701 110),Z4476,(R u110 Z701 110),(R u110 Z701 110)⟩,⟨(R u27 Z1397 27),(R Z5401 u112 112),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u110 Z2374 110),Z6818,(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3443,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u110 Z706 110),Z4508,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u27 Z1402 27),(R Z5420 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u110 Z2380 110),(R Z6829 u34 34),(R u110 Z2380 110),(R u110 Z2380 110)⟩⟩,⟨⟨Z151,Z3668,Z151,Z151⟩,⟨Z830,(R Z4757 u8 8),Z830,Z830⟩,⟨(R u27 Z1558 27),(R Z5992 u34 34),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2689 116),Z7041,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z387,(R (R Z3991 u8 8) u22 22),Z387,Z387⟩,⟨(R u116 Z1028 116),(R (R Z4884 u8 8) u112 112),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1813,Z6234,Z1813,Z1813⟩,⟨(R u121 Z2939 121),(R Z7249 u34 34),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4236,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1236,Z5163,Z1236,Z1236⟩,⟨Z2047,(R Z6539 u34 34),Z2047,Z2047⟩,⟨(R u110 Z3194 110),Z7640,(R u110 Z3194 110),(R u110 Z3194 110)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3508,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u47 Z731 47),Z4588,(R u47 Z731 47),(R u47 Z731 47)⟩,⟨Z1470,(R Z5472 u22 22),Z1470,Z1470⟩,⟨(R (R (R Z2461 u44 44) u46 46) u64 64),(R Z6891 u34 34),(R (R (R Z2461 u44 44) u46 46) u64 64),(R (R (R Z2461 u44 44) u46 46) u64 64)⟩⟩,⟨⟨Z184,Z3776,Z184,Z184⟩,⟨(R Z908 u22 22),(R Z4787 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u91 Z1598 91),Z6044,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R (R Z2778 u22 22) u38 38) u53 53),(R Z7072 u34 34),(R (R (R Z2778 u22 22) u38 38) u53 53),(R (R (R Z2778 u22 22) u38 38) u53 53)⟩⟩,⟨⟨Z403,(R Z4028 u8 8),Z403,Z403⟩,⟨Z1134,(R Z4955 u22 22),Z1134,Z1134⟩,⟨(R u116 Z1854 116),Z6282,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z2955 57),Z7335,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z605,Z4308,Z605,Z605⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5215 u22 22) u112 112),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2112,Z6720,Z2112,Z2112⟩,⟨(R u128 Z3294 128),Z7773,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z776 u111 111),(R Z4682 u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1513,(R Z5568 u112 112),Z1513,Z1513⟩,⟨(R u116 Z2568 116),Z6923,(R u116 Z2568 116),(R u116 Z2568 116)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3829,(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z934,(R (R (R Z4810 u8 8) u22 22) u124 124),Z934,Z934⟩,⟨Z1644,Z6106,Z1644,Z1644⟩,⟨(R u55 (R (R Z2827 u39 39) u53 53) 55),Z7120,(R u55 (R (R Z2827 u39 39) u53 53) 55),(R u55 (R (R Z2827 u39 39) u53 53) 55)⟩⟩,⟨⟨Z471,Z4123,Z471,Z471⟩,⟨(R u21 Z1151 21),Z5072,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1893 101),(R Z6361 u34 34),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R (R (R Z3073 u44 44) u52 52) u64 64),Z7408,(R (R (R Z3073 u44 44) u52 52) u64 64),(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R Z639 u5 5),(R Z4356 u22 22),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1347,(R Z5316 u22 22),Z1347,Z1347⟩,⟨(R u110 Z2161 110),Z6749,(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3615,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z803 u8 8),(R Z4734 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1539,Z5879,Z1539,Z1539⟩,⟨Z2592,(R Z6972 u34 34),Z2592,Z2592⟩⟩,⟨⟨Z332,Z3873,Z332,Z332⟩,⟨Z990,(R Z4838 u8 8),Z990,Z990⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6170,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u128 (R u116 Z2902 116) 128),Z7194,(R u128 (R u116 Z2902 116) 128),(R u128 (R u116 Z2902 116) 128)⟩⟩,⟨⟨Z500,(R Z4164 u112 112),Z500,Z500⟩,⟨Z1206,(R Z5100 u22 22),Z1206,Z1206⟩,⟨(R u101 Z1937 101),Z6482,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z3149 121),Z7501,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z674,Z4428,Z674,Z674⟩,⟨(R u91 Z1384 91),Z5352,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R u108 Z2275 108) u112 112) u124 124),Z6781,(R (R (R u108 Z2275 108) u112 112) u124 124),(R (R (R u108 Z2275 108) u112 112) u124 124)⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3449,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u110 Z710 110),Z4530,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u91 Z1422 91),(R Z5432 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u47 Z2386 47),(R Z6839 u34 34),(R u47 Z2386 47),(R u47 Z2386 47)⟩⟩,⟨⟨(R Z164 u8 8),Z3691,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z4764 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u27 Z1566 27),Z5996,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2696 116),Z7050,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z391,(R Z3998 u8 8),Z391,Z391⟩,⟨Z1032,(R (R Z4888 u8 8) u112 112),Z1032,Z1032⟩,⟨Z1818,Z6246,Z1818,Z1818⟩,⟨(R u121 Z2943 121),Z7269,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z566,Z4260,Z566,Z566⟩,⟨Z1240,(R Z5174 u112 112),Z1240,Z1240⟩,⟨Z2060,(R Z6559 u34 34),Z2060,Z2060⟩,⟨(R u128 (R u110 Z3198 110) 128),Z7652,(R u128 (R u110 Z3198 110) 128),(R u128 (R u110 Z3198 110) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z751,Z4632,Z751,Z751⟩,⟨(R Z1495 u85 85),(R (R Z5488 u22 22) u112 112),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u121 Z2516 121),Z6902,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨Z189,Z3786,Z189,Z189⟩,⟨Z914,(R Z4793 u8 8),Z914,Z914⟩,⟨Z1617,Z6058,Z1617,Z1617⟩,⟨Z2794,Z7083,Z2794,Z2794⟩⟩,⟨⟨(R u1 Z408 1),(R Z4036 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1138,(R Z4988 u124 124),Z1138,Z1138⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6306,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2979 121),Z7350,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z610 108),(R Z4319 u22 22),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5226,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2143 u34 34) u44 44) u46 46),Z6728,(R (R (R Z2143 u34 34) u44 44) u46 46),(R (R (R Z2143 u34 34) u44 44) u46 46)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3574,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z783,Z4690,Z783,Z783⟩,⟨(R Z1524 u22 22),(R Z5636 u112 112),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2574,Z6934,Z2574,Z2574⟩⟩,⟨⟨Z293,Z3837,Z293,Z293⟩,⟨(R u27 Z945 27),(R Z4815 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u128 Z1648 128),Z6114,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨Z2859,(R Z7134 u34 34),Z2859,Z2859⟩⟩,⟨⟨Z482,Z4128,Z482,Z482⟩,⟨(R u55 (R u21 Z1163 21) 55),Z5077,(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u101 Z1897 101),Z6366,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u57 Z3106 57),Z7426,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z644 u5 5),Z4372,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1354,(R Z5325 u22 22),Z1354,Z1354⟩,⟨(R u108 Z2200 108),Z6755,(R u108 Z2200 108),(R u108 Z2200 108)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z808,(R Z4738 u8 8),Z808,Z808⟩,⟨Z1543,Z5960,Z1543,Z1543⟩,⟨(R Z2618 u52 52),(R Z6982 u34 34),(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨Z347,Z3879,Z347,Z347⟩,⟨Z1001,(R (R Z4852 u8 8) u112 112),Z1001,Z1001⟩,⟨Z1760,Z6178,Z1760,Z1760⟩,⟨(R u57 Z2915 57),Z7207,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z507,Z4175,Z507,Z507⟩,⟨(R (R Z1222 u8 8) u22 22),Z5111,(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u101 Z1941 101),(R Z6496 u34 34),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z3167,(R Z7512 u34 34),Z3167,Z3167⟩⟩,⟨⟨Z682,Z4448,Z682,Z682⟩,⟨(R u91 Z1389 91),Z5362,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u47 (R u37 Z2291 37) 47),Z6785,(R u47 (R u37 Z2291 37) 47),(R u47 (R u37 Z2291 37) 47)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3473,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z714,Z4552,Z714,Z714⟩,⟨(R u91 Z1428 91),(R Z5441 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u47 Z2394 47),Z6853,(R u47 Z2394 47),(R u47 Z2394 47)⟩⟩,⟨⟨Z173,Z3708,Z173,Z173⟩,⟨Z883,(R Z4770 u8 8),Z883,Z883⟩,⟨(R u91 Z1584 91),Z6020,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2732 101),Z7057,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z395,(R Z4007 u8 8),Z395,Z395⟩,⟨Z1036,(R Z4906 u22 22),Z1036,Z1036⟩,⟨(R u108 Z1846 108),(R Z6253 u34 34),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z588 u44 44),Z4284,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1244,Z5195,Z1244,Z1244⟩,⟨(R u57 Z2067 57),Z6590,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3202,(R Z7689 u34 34),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,(R Z4656 u112 112),Z758,Z758⟩,⟨Z1500,(R (R Z5503 u22 22) u124 124),Z1500,Z1500⟩,⟨Z2537,(R Z6907 u34 34),Z2537,Z2537⟩⟩,⟨⟨Z193,Z3813,Z193,Z193⟩,⟨Z922,(R (R Z4799 u8 8) u22 22),Z922,Z922⟩,⟨(R Z1628 u64 64),(R Z6064 u34 34),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2802,Z7092,Z2802,Z2802⟩⟩,⟨⟨(R u65 Z434 65),(R Z4064 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1142 u85 85),(R Z5058 u22 22),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u108 Z1862 108),(R Z6312 u34 34),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2998 u124 124),Z7362,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z619,(R Z4328 u22 22),Z619,Z619⟩,⟨Z1307,Z5237,Z1307,Z1307⟩,⟨(R u110 Z2150 110),Z6734,(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨Z87,Z3593,Z87,Z87⟩,⟨Z790,Z4704,Z790,Z790⟩,⟨Z1528,Z5728,Z1528,Z1528⟩,⟨(R u116 Z2580 116),Z6938,(R u116 Z2580 116),(R u116 Z2580 116)⟩⟩,⟨⟨Z297,Z3859,Z297,Z297⟩,⟨(R u91 Z970 91),(R (R Z4823 u8 8) u124 124),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u128 Z1652 128),Z6126,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨Z2875,Z7176,Z2875,Z2875⟩⟩,⟨⟨Z486,Z4139,Z486,Z486⟩,⟨Z1182,(R Z5085 u124 124),Z1182,Z1182⟩,⟨(R u101 Z1902 101),(R Z6453 u34 34),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z3118 57),Z7436,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z665,(R Z4396 u112 112),Z665,Z665⟩,⟨Z1358,Z5336,Z1358,Z1358⟩,⟨(R u108 Z2253 108),Z6765,(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z815,(R (R Z4744 u8 8) u112 112),Z815,Z815⟩,⟨Z1547,Z5970,Z1547,Z1547⟩,⟨(R u116 Z2674 116),(R Z6992 u34 34),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z352,(R Z3978 u8 8),Z352,Z352⟩,⟨(R Z1013 u52 52),(R Z4857 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1765,(R Z6194 u34 34),Z1765,Z1765⟩,⟨(R u57 Z2929 57),Z7229,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z511,Z4184,Z511,Z511⟩,⟨(R (R Z1227 u8 8) u22 22),Z5123,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R (R Z2009 u111 111) u119 119),Z6522,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7523 u34 34),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z698,Z4464,Z698,Z698⟩,⟨(R u91 Z1393 91),Z5372,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2320 101),Z6797,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z718,Z4572,Z718,Z718⟩,⟨(R u21 Z1455 21),(R Z5452 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u47 (R Z2404 u39 39) 47),Z6886,(R u47 (R Z2404 u39 39) 47),(R u47 (R Z2404 u39 39) 47)⟩⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z899,(R Z4780 u8 8),Z899,Z899⟩,⟨(R u91 Z1591 91),Z6036,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2764,Z7065,Z2764,Z2764⟩⟩,⟨⟨Z399,(R Z4020 u8 8),Z399,Z399⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),Z4933,(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53)⟩,⟨(R u116 Z1850 116),Z6258,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z2951 57),Z7312,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4300,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1251,(R Z5208 u22 22),Z1251,Z1251⟩,⟨(R u121 Z2096 121),Z6715,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u55 (R u47 Z3225 47) 55),Z7709,(R u55 (R u47 Z3225 47) 55),(R u55 (R u47 Z3225 47) 55)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z772 u111 111),(R Z4672 u112 112),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1506,Z5517,Z1506,Z1506⟩,⟨(R (R Z2562 u34 34) u52 52),Z6917,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩⟩,⟨⟨Z247,Z3820,Z247,Z247⟩,⟨Z930,(R (R Z4803 u8 8) u22 22),Z930,Z930⟩,⟨(R u128 Z1636 128),Z6072,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨(R u55 Z2811 55),Z7110,(R u55 Z2811 55),(R u55 Z2811 55)⟩⟩,⟨⟨(R u65 Z450 65),Z4098,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1146 u85 85),Z5065,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u101 Z1889 101),Z6338,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7400,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z628,(R Z4348 u22 22),Z628,Z628⟩,⟨Z1330,Z5309,Z1330,Z1330⟩,⟨(R u108 Z2157 108),Z6739,(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z799 u8 8),Z4720,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1535,Z5764,Z1535,Z1535⟩,⟨Z2584,Z6950,Z2584,Z2584⟩⟩,⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3863,(R (R (R Z323 u5 5) u8 8) u39 39),(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z980 91),(R Z4828 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6138,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2898 116),Z7188,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z496,Z4152,Z496,Z496⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z5091 u22 22),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6458,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨(R u121 Z3138 121),(R Z7450 u34 34),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z670,Z4408,Z670,Z670⟩,⟨(R u91 Z1380 91),Z5341,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u108 Z2271 108) u112 112),Z6770,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3376⟩⟩,⟨⟨⟨Z139,Z3658,Z139,Z139⟩,⟨(R Z826 u112 112),(R (R Z4753 u8 8) u22 22),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1551,Z5986,Z1551,Z1551⟩,⟨(R u116 Z2680 116),Z7006,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z383,(R Z3983 u8 8),Z383,Z383⟩,⟨Z1021,(R (R Z4865 u8 8) u124 124),Z1021,Z1021⟩,⟨(R Z1788 u39 39),Z6202,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u121 Z2933 121),Z7239,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4216,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1231,(R Z5141 u112 112),Z1231,Z1231⟩,⟨(R (R (R Z2033 u8 8) u38 38) u39 39),(R Z6535 u34 34),(R (R (R Z2033 u8 8) u38 38) u39 39),(R (R (R Z2033 u8 8) u38 38) u39 39)⟩,⟨(R u128 (R u110 Z3187 110) 128),Z7543,(R u128 (R u110 Z3187 110) 128),(R u128 (R u110 Z3187 110) 128)⟩⟩,⟨⟨Z702,(R Z4488 u112 112),Z702,Z702⟩,⟨(R u27 Z1398 27),(R Z5415 u124 124),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R (R u110 Z2376 110) u112 112),(R Z6819 u34 34),(R (R u110 Z2376 110) u112 112),(R (R u110 Z2376 110) u112 112)⟩,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3445,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u110 Z707 110),Z4516,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u27 Z1403 27),(R (R Z5424 u22 22) u112 112),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R u110 Z2381 110) u112 112),Z6830,(R (R u110 Z2381 110) u112 112),(R (R u110 Z2381 110) u112 112)⟩⟩,⟨⟨Z161,Z3670,Z161,Z161⟩,⟨(R u1 Z833 1),(R Z4759 u8 8),(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u27 Z1559 27),Z5993,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2692 116),Z7042,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z388,(R (R Z3992 u8 8) u22 22),Z388,Z388⟩,⟨Z1029,(R (R Z4885 u8 8) u112 112),Z1029,Z1029⟩,⟨Z1814,Z6236,Z1814,Z1814⟩,⟨(R u121 Z2940 121),(R Z7254 u34 34),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4239,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1237,(R Z5165 u112 112),Z1237,Z1237⟩,⟨Z2056,(R Z6540 u34 34),Z2056,Z2056⟩,⟨(R u128 Z3195 128),(R Z7643 u34 34),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3510,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u47 Z733 47),Z4608,(R u47 Z733 47),(R u47 Z733 47)⟩,⟨Z1476,(R Z5477 u22 22),Z1476,Z1476⟩,⟨Z2488,Z6892,Z2488,Z2488⟩⟩,⟨⟨Z185,Z3778,Z185,Z185⟩,⟨(R Z909 u22 22),(R Z4788 u8 8),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1606,Z6046,Z1606,Z1606⟩,⟨(R (R Z2779 u22 22) u38 38),Z7073,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z404,(R Z4032 u8 8),Z404,Z404⟩,⟨Z1135,(R Z4962 u22 22),Z1135,Z1135⟩,⟨(R u108 Z1855 108),Z6284,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z2956 57),Z7340,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4312,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5218 u22 22),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2117,(R Z6721 u34 34),Z2117,Z2117⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z777,(R Z4684 u124 124),Z777,Z777⟩,⟨Z1516,Z5582,Z1516,Z1516⟩,⟨(R u116 Z2570 116),Z6924,(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨Z284,Z3830,Z284,Z284⟩,⟨Z935,(R (R Z4811 u8 8) u22 22),Z935,Z935⟩,⟨(R u128 Z1645 128),Z6108,(R u128 Z1645 128),(R u128 Z1645 128)⟩,⟨(R u55 (R (R Z2829 u39 39) u53 53) 55),Z7125,(R u55 (R (R Z2829 u39 39) u53 53) 55),(R u55 (R (R Z2829 u39 39) u53 53) 55)⟩⟩,⟨⟨Z475,Z4124,Z475,Z475⟩,⟨(R u55 (R u21 Z1152 21) 55),Z5074,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R u101 Z1894 101),(R Z6362 u34 34),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z3076 u44 44) u52 52),Z7423,(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R Z640 u5 5),(R (R Z4360 u22 22) u124 124),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1348,(R (R Z5320 u22 22) u112 112),Z1348,Z1348⟩,⟨Z2170,Z6750,Z2170,Z2170⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z804,(R Z4735 u8 8),Z804,Z804⟩,⟨Z1540,Z5919,Z1540,Z1540⟩,⟨Z2594,Z6973,Z2594,Z2594⟩⟩,⟨⟨Z334,Z3874,Z334,Z334⟩,⟨Z992,(R (R Z4842 u8 8) u112 112),Z992,Z992⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6172,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u128 (R u116 Z2903 116) 128),Z7199,(R u128 (R u116 Z2903 116) 128),(R u128 (R u116 Z2903 116) 128)⟩⟩,⟨⟨Z501,Z4166,Z501,Z501⟩,⟨Z1208,(R Z5101 u22 22),Z1208,Z1208⟩,⟨(R u101 Z1938 101),(R Z6493 u34 34),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u121 Z3150 121),(R Z7502 u34 34),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z676,Z4432,Z676,Z676⟩,⟨(R u91 Z1385 91),(R Z5356 u112 112),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2276,Z6782,Z2276,Z2276⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3469,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z711,Z4536,Z711,Z711⟩,⟨(R u91 Z1423 91),(R Z5435 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u47 Z2388 47),(R Z6840 u34 34),(R u47 Z2388 47),(R u47 Z2388 47)⟩⟩,⟨⟨(R Z166 u8 8),Z3692,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u65 Z859 65),(R (R Z4765 u8 8) u124 124),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1570 27),Z5998,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7053,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z392,(R Z3999 u8 8),Z392,Z392⟩,⟨(R u116 Z1033 116),(R (R Z4898 u8 8) u124 124),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1825,Z6248,Z1825,Z1825⟩,⟨(R u121 Z2944 121),Z7293,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z567,Z4271,Z567,Z567⟩,⟨Z1241,(R (R Z5175 u112 112) u124 124),Z1241,Z1241⟩,⟨(R Z2061 u112 112),(R Z6560 u34 34),(R Z2061 u112 112),(R Z2061 u112 112)⟩,⟨(R u128 Z3199 128),Z7657,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z752,Z4636,Z752,Z752⟩,⟨Z1496,(R (R Z5490 u22 22) u112 112),Z1496,Z1496⟩,⟨(R u121 Z2519 121),Z6903,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z190,Z3789,Z190,Z190⟩,⟨Z918,(R Z4795 u8 8),Z918,Z918⟩,⟨Z1620,(R Z6061 u34 34),Z1620,Z1620⟩,⟨Z2797,Z7084,Z2797,Z2797⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4040 u8 8) u124 124),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1139,Z5008,Z1139,Z1139⟩,⟨(R u108 Z1859 108),(R Z6309 u34 34),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2980 121),(R Z7353 u34 34),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u108 Z611 108),(R Z4320 u22 22),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5228 u112 112),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6731,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3575,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z784,Z4692,Z784,Z784⟩,⟨(R Z1525 u22 22),(R Z5644 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2577,Z6935,Z2577,Z2577⟩⟩,⟨⟨Z294,Z3839,Z294,Z294⟩,⟨(R u27 Z954 27),(R Z4816 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1649,Z6116,Z1649,Z1649⟩,⟨(R u55 Z2862 55),Z7142,(R u55 Z2862 55),(R u55 Z2862 55)⟩⟩,⟨⟨Z483,(R Z4131 u22 22),Z483,Z483⟩,⟨(R u55 (R u21 Z1164 21) 55),Z5079,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨(R u101 Z1898 101),Z6370,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z3111 57),Z7431,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z647,Z4380,Z647,Z647⟩,⟨Z1355,Z5327,Z1355,Z1355⟩,⟨(R u108 Z2205 108),Z6756,(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3644,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z809,(R Z4739 u8 8),Z809,Z809⟩,⟨Z1544,Z5962,Z1544,Z1544⟩,⟨(R u116 Z2623 116),Z6983,(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨Z348,Z3881,Z348,Z348⟩,⟨Z1003,(R Z4853 u8 8),Z1003,Z1003⟩,⟨Z1761,Z6186,Z1761,Z1761⟩,⟨(R u57 Z2917 57),Z7212,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z508,Z4176,Z508,Z508⟩,⟨(R Z1223 u22 22),Z5115,(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨(R u101 Z1985 101),Z6498,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z3176,Z7514,Z3176,Z3176⟩⟩,⟨⟨Z683,Z4452,Z683,Z683⟩,⟨(R u91 Z1390 91),(R Z5366 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6790,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3475,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u110 Z715 110),Z4560,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R Z1446 u124 124),(R Z5443 u22 22),(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u47 Z2395 47),Z6860,(R u47 Z2395 47),(R u47 Z2395 47)⟩⟩,⟨⟨Z174,Z3712,Z174,Z174⟩,⟨Z885,(R Z4772 u8 8),Z885,Z885⟩,⟨(R u91 Z1585 91),Z6030,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2734 101),(R Z7058 u34 34),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z396,(R Z4008 u8 8),Z396,Z396⟩,⟨(R u21 Z1053 21),Z4908,(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u116 Z1847 116),(R Z6254 u34 34),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z2948 57),Z7299,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4290,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1247,Z5196,Z1247,Z1247⟩,⟨(R u57 Z2076 57),Z6618,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u110 Z3203 110),(R Z7694 u34 34),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z761,(R Z4659 u112 112),Z761,Z761⟩,⟨Z1501,(R Z5505 u22 22),Z1501,Z1501⟩,⟨Z2541,Z6908,Z2541,Z2541⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3816,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z924,(R (R Z4800 u8 8) u22 22),Z924,Z924⟩,⟨(R Z1629 u64 64),Z6066,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨Z2803,Z7107,Z2803,Z2803⟩⟩,⟨⟨(R u65 Z437 65),Z4079,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1143 u85 85),Z5059,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u116 Z1863 116),Z6314,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7367,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z621,(R Z4336 u22 22),Z621,Z621⟩,⟨Z1321,Z5264,Z1321,Z1321⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6736,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3596,Z88,Z88⟩,⟨Z793,Z4708,Z793,Z793⟩,⟨Z1531,(R Z5734 u112 112),Z1531,Z1531⟩,⟨(R u116 Z2581 116),Z6943,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨Z298,Z3860,Z298,Z298⟩,⟨(R u91 Z971 91),(R Z4824 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1653,(R Z6130 u34 34),Z1653,Z1653⟩,⟨(R (R Z2885 u52 52) u64 64),(R Z7178 u34 34),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨Z488,Z4147,Z488,Z488⟩,⟨(R Z1195 u85 85),Z5086,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1903 101),(R Z6454 u34 34),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u121 Z3132 121),Z7441,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z666,Z4398,Z666,Z666⟩,⟨(R u27 Z1377 27),(R Z5337 u124 124),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2258 108),Z6767,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3652,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z817,(R Z4750 u8 8),Z817,Z817⟩,⟨Z1548,Z5974,Z1548,Z1548⟩,⟨(R u116 Z2676 116),(R Z6993 u34 34),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z380,(R Z3979 u8 8),Z380,Z380⟩,⟨(R Z1014 u52 52),(R (R Z4861 u8 8) u112 112),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1773,(R Z6196 u34 34),Z1773,Z1773⟩,⟨(R u121 Z2930 121),Z7230,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4195 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1228,(R Z5124 u124 124),Z1228,Z1228⟩,⟨Z2011,Z6524,Z2011,Z2011⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7528 u34 34),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z699,Z4468,Z699,Z699⟩,⟨(R u27 Z1395 27),Z5378,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z6798,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z724,Z4576,Z724,Z724⟩,⟨(R u21 Z1456 21),(R (R Z5457 u22 22) u112 112),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u47 (R Z2406 u39 39) 47),Z6887,(R u47 (R Z2406 u39 39) 47),(R u47 (R Z2406 u39 39) 47)⟩⟩,⟨⟨Z179,Z3760,Z179,Z179⟩,⟨(R Z904 u22 22),(R Z4783 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u91 Z1592 91),Z6038,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2774 u38 38) u53 53),Z7068,(R (R Z2774 u38 38) u53 53),(R (R Z2774 u38 38) u53 53)⟩⟩,⟨⟨Z400,(R (R Z4022 u8 8) u112 112),Z400,Z400⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),(R Z4937 u22 22),(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨Z1851,Z6262,Z1851,Z1851⟩,⟨(R u57 Z2952 57),Z7332,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z602,(R Z4303 u124 124),Z602,Z602⟩,⟨Z1252,(R Z5210 u22 22),Z1252,Z1252⟩,⟨(R u121 Z2100 121),Z6716,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u128 Z3241 128),(R Z7733 u34 34),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z773 u111 111),Z4676,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1507,Z5521,Z1507,Z1507⟩,⟨(R Z2563 u52 52),Z6918,(R Z2563 u52 52),(R Z2563 u52 52)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3823,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z931,(R (R (R Z4806 u8 8) u22 22) u112 112),Z931,Z931⟩,⟨Z1640,Z6090,Z1640,Z1640⟩,⟨(R u55 Z2813 55),Z7115,(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨Z455,Z4107,Z455,Z455⟩,⟨Z1147,(R Z5066 u112 112),Z1147,Z1147⟩,⟨(R u101 Z1890 101),Z6340,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7401 u34 34),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z630,(R Z4352 u22 22),Z630,Z630⟩,⟨Z1331,(R Z5313 u22 22),Z1331,Z1331⟩,⟨(R u108 Z2158 108),Z6740,(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z800,(R Z4724 u124 124),Z800,Z800⟩,⟨Z1536,Z5785,Z1536,Z1536⟩,⟨Z2585,Z6951,Z2585,Z2585⟩⟩,⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3864,(R (R (R Z324 u5 5) u8 8) u39 39),(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u91 Z982 91),(R (R Z4831 u8 8) u112 112),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6140,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u128 Z2899 128),Z7191,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨Z497,Z4154,Z497,Z497⟩,⟨(R Z1199 u119 119),(R Z5094 u22 22),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u101 Z1934 101),Z6460,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z3142 121),Z7453,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z671,(R Z4412 u124 124),Z671,Z671⟩,⟨(R u91 Z1381 91),(R Z5345 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R (R u108 Z2272 108) u112 112) u124 124),Z6771,(R (R (R u108 Z2272 108) u112 112) u124 124),(R (R (R u108 Z2272 108) u112 112) u124 124)⟩,Z3378⟩⟩,⟨⟨⟨Z141,Z3661,Z141,Z141⟩,⟨(R Z827 u112 112),(R Z4754 u8 8),(R Z827 u112 112),(R Z827 u112 112)⟩,⟨Z1552,(R Z5989 u34 34),Z1552,Z1552⟩,⟨(R u116 Z2683 116),Z7013,(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z384,(R Z3984 u8 8),Z384,Z384⟩,⟨(R u116 Z1022 116),(R Z4867 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1791 u39 39),Z6204,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u121 Z2934 121),Z7240,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4224,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1232,Z5144,Z1232,Z1232⟩,⟨(R (R (R Z2034 u8 8) u38 38) u39 39),(R Z6536 u34 34),(R (R (R Z2034 u8 8) u38 38) u39 39),(R (R (R Z2034 u8 8) u38 38) u39 39)⟩,⟨(R u128 Z3188 128),(R Z7633 u34 34),(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z703,Z4490,Z703,Z703⟩,⟨(R u27 Z1399 27),(R Z5416 u124 124),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R (R u110 Z2377 110) u112 112),Z6820,(R (R u110 Z2377 110) u112 112),(R (R u110 Z2377 110) u112 112)⟩,Z3436⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39109 ok39109)
