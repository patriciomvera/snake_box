import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s36692 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9482761497348356702400) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 1035935128356700206) (lf 2751782921) (lf 2751782921)) (node (lf 141300197728417) (lf 1080987068756918336) (lf 141300197728417) (lf 141300197728417)) (node (lf 15906676933) (lf 103363488825404) (lf 15906676933) (lf 15906676933))) (node (node (lf 11879456905) (lf 3408193) (lf 11879456905) (lf 11879456905)) (node (lf 35737416622125) (lf 1026943873429831776) (lf 35737416622125) (lf 35737416622125)) (node (lf 1053962173398220994) (lf 12013633606) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9298240007367613317292) (lf 990876586591518746) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10805780617) (lf 3539315) (lf 10805780617) (lf 10805780617)) (node (lf 9076653869361316282518) (lf 1135030261064368224) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14430150857) (lf 107764152664132) (lf 14430150857) (lf 14430150857)) (node (lf 9298276040562678857908) (lf 999895880608383024) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 14966579351) (lf 878294296783290396) (lf 14966579351) (lf 14966579351)) (node (lf 103916399665309) (lf 9150620974244193681436) (lf 103916399665309) (lf 103916399665309)) (node (lf 53332690034775) (lf 8117360100739585015816) (lf 53332690034775) (lf 53332690034775)) (node (lf 139104127525053) (lf 1071977664975962182) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4764917767) (lf 3195163) (lf 4764917767) (lf 4764917767)) (node (lf 128655344124076) (lf 1144021519816441908) (lf 128655344124076) (lf 128655344124076)) (node (lf 1614019) (lf 1135039060915486792) (lf 1614019) (lf 1614019)) (node (lf 6913040457) (lf 122055186694214) (lf 6913040457) (lf 6913040457))) (node (node (lf 12147990675) (lf 3244363) (lf 12147990675) (lf 12147990675)) (node (lf 106114751766697) (lf 1135033563021803622) (lf 106114751766697) (lf 106114751766697)) (node (lf 1827023) (lf 135805659086958) (lf 1827023) (lf 1827023)) (node (lf 8855513644349823500462) (lf 846764696245076000) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 981886983952629915) (lf 3359103) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12953526425) (lf 8412426952121298173980) (lf 12953526425) (lf 12953526425)) (node (lf 15101141145) (lf 135805524607046) (lf 15101141145) (lf 15101141145)) (node (lf 1153058410315284664) (lf 8707746011679214305340) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10625756967207516225564) (lf 878294296917508126) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697948) (lf 8486511167091189219358) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140202699514015) (lf 8707745983091911983112) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304358985951) (lf 1153051255569743952) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 110511187370119) (lf 3440943) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879686285) (lf 1026927930309902400) (lf 11879686285) (lf 11879686285)) (node (lf 98530627489893313900199942) (lf 1135043461646352504) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960547) (lf 1071986463082397804) (lf 7449960547) (lf 7449960547))) (node (node (lf 2080563219) (lf 3424599) (lf 2080563219) (lf 2080563219)) (node (lf 483379) (lf 1116978479159509020) (lf 483379) (lf 483379)) (node (lf 51132995625029) (lf 846775148047990832) (lf 51132995625029) (lf 51132995625029)) (node (lf 111830139851395718072385586) (lf 1153009474127577120) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 103914386186381) (lf 107214867136570) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325083) (lf 7379481341585722294300) (lf 12819325083) (lf 12819325083)) (node (lf 16846135515) (lf 693631317556019208) (lf 16846135515) (lf 16846135515)) (node (lf 9372081034554964132026) (lf 9445723861019995635772) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123708011454621) (lf 878300894658461736) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953575599) (lf 7084387488397454164012) (lf 12953575599) (lf 12953575599)) (node (lf 70925010313249) (lf 8781713103371979554824) (lf 70925010313249) (lf 70925010313249)) (lf 70927023808609))) (node (node (node (lf 112161729937549) (lf 3424567) (lf 112161729937549) (lf 112161729937549)) (node (lf 12819243183) (lf 1144024269602144328) (lf 12819243183) (lf 12819243183)) (node (lf 647235) (lf 1112510063367127048) (lf 647235) (lf 647235)) (node (lf 1639370194860933164) (lf 9445525683944693301274) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1261038684137005078) (lf 3211625) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 516119) (lf 1008911879311720512) (lf 516119) (lf 516119)) (node (lf 16443416773) (lf 1153057306105086000) (lf 16443416773) (lf 16443416773)) (node (lf 8389566565) (lf 8117414165925346115632) (lf 8389566565) (lf 8389566565))) (node (node (lf 34636831121435) (lf 878294296514854936) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723839311925) (lf 8412670146501176623132) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492372788973043740) (lf 693629114774667272) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792886373586534460) (lf 1071964470836330564) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15302230184) (lf 900827139401121836) (lf 15302230184) (lf 15302230184)) (node (lf 70922862567457) (lf 8412580087702768582708) (lf 70922862567457) (lf 70922862567457)) (node (lf 6913040483) (lf 87970326118432) (lf 6913040483) (lf 6913040483)) (lf 141304358904001)))) (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 3825541129) (lf 1144021519413788718) (lf 3825541129) (lf 3825541129)) (node (lf 141300197630113) (lf 1135039060378615872) (lf 141300197630113) (lf 141300197630113)) (node (lf 7449927779) (lf 1062952875548573756) (lf 7449927779) (lf 7449927779))) (node (node (lf 97317584773261) (lf 3178821) (lf 97317584773261) (lf 97317584773261)) (node (lf 1369129474381430828) (lf 131956429316192) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 15906611405) (lf 9396215888) (lf 15906611405) (lf 15906611405)) (node (lf 69826438291503) (lf 1153006175592775706) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 32437673631771) (lf 3424633) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639541) (lf 1135033559599251558) (lf 8120639541) (lf 8120639541)) (node (lf 16711950551) (lf 1112510067393658948) (lf 16711950551) (lf 16711950551)) (node (lf 974935) (lf 8191345257408394657840) (lf 974935) (lf 974935))) (node (node (lf 18144022470681) (lf 878304192388087836) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100906021021) (lf 9298275991627431346204) (lf 139100906021021) (lf 139100906021021)) (node (lf 69825498701855) (lf 9445525674049088651272) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445872513899808129212) (lf 1153043558988234822) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3326235) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 963877535123947578) (lf 59927477755949) (lf 59927477755949)) (node (lf 55531042054213) (lf 1080987070233313366) (lf 55531042054213) (lf 55531042054213)) (node (lf 6912811049) (lf 120955675050064) (lf 6912811049) (lf 6912811049))) (node (node (lf 14295474329) (lf 3178833) (lf 14295474329) (lf 14295474329)) (node (lf 132504104607917) (lf 139654084452478) (lf 132504104607917) (lf 132504104607917)) (node (lf 1513262256791076936) (lf 806241100657721370) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 132507192107185) (lf 882793492593016864) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 33537319477275) (lf 3506559) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711622809) (lf 7379454319987958022172) (lf 16711622809) (lf 16711622809)) (node (lf 1008923978503880856) (lf 140754065293382) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 8389615707) (lf 990895278289109052) (lf 8389615707) (lf 8389615707))) (node (node (lf 106113677910173) (lf 878307491057238046) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564735) (lf 9298194927933650157598) (lf 1564735) (lf 1564735)) (node (lf 9371954918371161129118) (lf 999873890375745544) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358756543) (lf 8781713150650979549278) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 110512261243017) (lf 3244337) (lf 110512261243017) (lf 110512261243017)) (node (lf 130304007577741) (lf 1135014321366990912) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120453701) (lf 98415687041032) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 7231844337501482516506) (lf 16846266603) (lf 16846266603))) (node (node (lf 10268893319) (lf 3195229) (lf 10268893319) (lf 10268893319)) (node (lf 1466515) (lf 131952670801960) (lf 1466515) (lf 1466515)) (node (lf 1531287651155091538) (lf 96761721282608) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 2056439) (lf 1071944679627030560) (lf 2056439) (lf 2056439))) (node (node (lf 12684894365) (lf 117660831580246) (lf 12684894365) (lf 12684894365)) (node (lf 1548349) (lf 7379535384781250838556) (lf 1548349) (lf 1548349)) (node (lf 14967070875) (lf 882782501905924104) (lf 14967070875) (lf 14967070875)) (node (lf 68727732019293) (lf 8781713131959281877052) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123708011454609) (lf 963877533915988008) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325087) (lf 1080969475228434476) (lf 12819325087) (lf 12819325087)) (node (lf 12987084341976316379168) (lf 882790198755754010) (lf 12987084341976316379168) (lf 12987084341976316379168)) (lf 70926889590849))) (node (node (node (lf 11745239175) (lf 3391803) (lf 11745239175) (lf 11745239175)) (node (lf 131403519221927) (lf 1035944475614822484) (lf 131403519221927) (lf 131403519221927)) (node (lf 876635) (lf 135800021942298) (lf 876635) (lf 876635)) (node (lf 139104127639781) (lf 8707709964190497603610) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 10805780631) (lf 3244397) (lf 10805780631) (lf 10805780631)) (node (lf 1515687) (lf 1135012668878323776) (lf 1515687) (lf 1515687)) (node (lf 14832804037) (lf 135802303070268) (lf 14832804037) (lf 14832804037)) (node (lf 7852564533) (lf 882802289357127728) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357615255) (lf 900827138058944536) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570810925) (lf 8412679153700431380508) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709890928797) (lf 6936696422425988169736) (lf 123709890928797) (lf 123709890928797)) (node (lf 139105067180253) (lf 8781641078763290329156) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3154452519) (lf 131952938418187) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268288176160) (lf 9298167918430513791028) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15772459235) (lf 1071944681640542240) (lf 15772459235) (lf 15772459235)) (lf 141304224686305)))) (node (node (node (node (lf 1204359) (lf 3227913) (lf 1204359) (lf 1204359)) (node (lf 12416589993) (lf 954870335466537012) (lf 12416589993) (lf 12416589993)) (node (lf 9445602264933595480224) (lf 1080987069293789256) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6912794663) (lf 107761535418436) (lf 6912794663) (lf 6912794663))) (node (node (lf 1812127763) (lf 3293509) (lf 1812127763) (lf 1812127763)) (node (lf 97318524526737) (lf 1035953271707844708) (lf 97318524526737) (lf 97318524526737)) (node (lf 1695823) (lf 135804585345118) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 792721500716531744) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 85232590957988797898440714) (lf 3539321) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3825541145) (lf 139654084034686) (lf 3825541145) (lf 3825541145)) (node (lf 16711868569) (lf 1112519962998456388) (lf 16711868569) (lf 16711868569)) (node (lf 2023639) (lf 9445732861622180626480) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793625) (lf 963877533110681628) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557073053) (lf 8486276979910565527582) (lf 106115557073053) (lf 106115557073053)) (node (lf 105784551419033653416149022) (lf 8117414143935113560072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023726687) (lf 999920069864292432) (lf 70927023726687) (lf 70927023726687)))) (node (node (node (lf 40134926082057) (lf 3178785) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906250925) (lf 131954483085370) (lf 15906250925) (lf 15906250925)) (node (lf 125907840344261) (lf 1080990369439334496) (lf 125907840344261) (lf 125907840344261)) (node (lf 8120770601) (lf 140746884644944) (lf 8120770601) (lf 8120770601))) (node (node (lf 116558702772370) (lf 3293521) (lf 116558702772370) (lf 116558702772370)) (node (lf 132503030800529) (lf 810731505474502680) (lf 132503030800529) (lf 132503030800529)) (node (lf 5839167571) (lf 806241101060374560) (lf 5839167571) (lf 5839167571)) (node (lf 132507124990128) (lf 8707745996286051516448) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10478164998020239958042) (lf 109964249595915) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 11585104751533025091634) (lf 8412471988117571960860) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1117015867118911640) (lf 129754385449040) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114833147) (lf 1153024867290366012) (lf 17114833147) (lf 17114833147))) (node (node (lf 123705863954585) (lf 1008913529518686238) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523358271) (lf 9371846801737359360040) (lf 8523358271) (lf 8523358271)) (node (lf 53332690051153) (lf 990866690986868744) (lf 53332690051153) (lf 53332690051153)) (lf 9445881521099734106302))) (node (node (node (lf 900812294652502150) (lf 3375413) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 130304812884109) (lf 1008916280780783688) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535120453641) (lf 1112477078017802248) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958123) (lf 8707583863400931000346) (lf 1958123) (lf 1958123))) (node (node (lf 10671546503) (lf 3162463) (lf 10671546503) (lf 10671546503)) (node (lf 12685090997) (lf 864790094165835828) (lf 12685090997) (lf 12685090997)) (node (lf 14295916741) (lf 98418102501424) (lf 14295916741) (lf 14295916741)) (node (lf 2056371) (lf 8781641058972081029152) (lf 2056371) (lf 2056371))) (node (node (lf 121508719763613) (lf 16107307019) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311931) (lf 1080969474154692636) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718605909) (lf 999876092217769992) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889361469) (lf 990899676335620164) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8265006124671624773776) (lf 131952670171176) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 17114325151) (lf 1080990365949673516) (lf 17114325151) (lf 17114325151)) (node (lf 17248821471) (lf 999883789067599898) (lf 17248821471) (lf 17248821471)) (lf 141304359002361))) (node (node (node (lf 113260302041222) (lf 3522875) (lf 113260302041222) (lf 113260302041222)) (node (lf 1433767) (lf 1144030866671910996) (lf 1433767) (lf 1433767)) (node (lf 1794253) (lf 135800424595488) (lf 1794253) (lf 1794253)) (node (lf 139104396091565) (lf 882790194729222170) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10268893321) (lf 3162479) (lf 10268893321) (lf 10268893321)) (node (lf 1466535) (lf 1144024266179592264) (lf 1466535) (lf 1466535)) (node (lf 52232641372183) (lf 1062952874139287612) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114389) (lf 9445615768031868780592) (lf 16712114389) (lf 16712114389))) (node (node (lf 10805829783) (lf 1026927927625547800) (lf 10805829783) (lf 10805829783)) (node (lf 95509714830349899919687724) (lf 1080987066340999196) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 139103053717661) (lf 8117288043145546956808) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304224719069) (lf 9445795923012080205892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11342766215) (lf 1135014320024813612) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744829) (lf 1080973874214535226) (lf 141300197744829) (lf 141300197744829)) (node (lf 7315693637) (lf 96766419058736) (lf 7315693637) (lf 7315693637)) (lf 141303956250817)))) (node (node (node (node (lf 4630585349) (lf 3424537) (lf 4630585349) (lf 4630585349)) (node (lf 12550791341) (lf 1035935128759353396) (lf 12550791341) (lf 12550791341)) (node (lf 565315) (lf 9371972920119112007752) (lf 565315) (lf 565315)) (node (lf 135255434215590) (lf 1071964472849842244) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 10403111059) (lf 3227975) (lf 10403111059) (lf 10403111059)) (node (lf 132503030849705) (lf 1144039662764933220) (lf 132503030849705) (lf 132503030849705)) (node (lf 6375989319) (lf 135805524869228) (lf 6375989319) (lf 6375989319)) (node (lf 140203907735727) (lf 8781442900588476366880) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 102815008776339) (lf 3391869) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622761) (lf 1080987066072563736) (lf 12416622761) (lf 12416622761)) (node (lf 16711852233) (lf 135804450734150) (lf 16711852233) (lf 16711852233)) (node (lf 13872528070710259515448) (lf 882808885755805756) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 53330676293661) (lf 131954482839580) (lf 53330676293661) (lf 53330676293661)) (node (lf 139100905971885) (lf 1080969474288910366) (lf 139100905971885) (lf 139100905971885)) (node (lf 123710025162911) (lf 9445579717244617195528) (lf 123710025162911) (lf 123710025162911)) (node (lf 115457138711704186634616894) (lf 1062971565098647632) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 9740205152083657170950) (lf 3293473) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 12684992653) (lf 900827140743299136) (lf 12684992653) (lf 12684992653)) (node (lf 1026937276696404162) (lf 1080990369707769956) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1925227) (lf 1153042460282191964) (lf 1925227) (lf 1925227))) (node (node (lf 116560313417880) (lf 3490133) (lf 116560313417880) (lf 116560313417880)) (node (lf 8855301943827497320592) (lf 900805697045331996) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430134419) (lf 98417028759584) (lf 14430134419) (lf 14430134419)) (node (lf 974965) (lf 990879885126320160) (lf 974965) (lf 974965))) (node (node (lf 121506840682651) (lf 107213659177000) (lf 121506840682651) (lf 121506840682651)) (node (lf 138001528627387) (lf 9297915703657241051164) (lf 138001528627387) (lf 138001528627387)) (node (lf 8255168603) (lf 140749501890640) (lf 8255168603) (lf 8255168603)) (node (lf 17114816747) (lf 1071960072789819452) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677893785) (lf 1116999920575774750) (lf 106113677893785) (lf 106113677893785)) (node (lf 4228243487) (lf 6862999537914772619308) (lf 4228243487) (lf 4228243487)) (node (lf 53332689952801) (lf 8707854069482969071624) (lf 53332689952801) (lf 53332689952801)) (lf 2105473))) (node (node (node (lf 112711552868493) (lf 3506485) (lf 112711552868493) (lf 112711552868493)) (node (lf 11142328850567662002214) (lf 1117002671837872200) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 4899512329) (lf 135798813409288) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478821) (lf 792718201510559770) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1253401) (lf 3440993) (lf 1253401) (lf 1253401)) (node (lf 2007221) (lf 1116991673299042356) (lf 2007221) (lf 2007221)) (node (lf 14295916741) (lf 999895880608145456) (lf 14295916741) (lf 14295916741)) (node (lf 8389599349) (lf 8781713116566119088160) (lf 8389599349) (lf 8389599349))) (node (node (lf 121508719730829) (lf 138551552508028) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860077) (lf 1080973872201269276) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725718556701) (lf 5903651732698609958920) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419772) (lf 1153029265336877124) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 15369347241) (lf 1144021519011135528) (lf 15369347241) (lf 15369347241)) (node (lf 70922862583841) (lf 7084387492795500675124) (lf 70922862583841) (lf 70922862583841)) (node (lf 15101304993) (lf 792721504743063584) (lf 15101304993) (lf 15101304993)) (lf 141304358969585))) (node (node (node (lf 9731940489) (lf 3309885) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 131955758227542) (lf 16040452263) (lf 16040452263)) (node (lf 1925327) (lf 135802303643708) (lf 1925327) (lf 1925327)) (node (lf 9298240007368016167084) (lf 999883785980395546) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12416393353) (lf 3359091) (lf 12416393353) (lf 12416393353)) (node (lf 2023615) (lf 1026943870007279712) (lf 2023615) (lf 2023615)) (node (lf 14967038163) (lf 1153057306910392380) (lf 14967038163) (lf 14967038163)) (node (lf 16980549813) (lf 1062946276331012144) (lf 16980549813) (lf 16980549813))) (node (node (lf 122608365609119) (lf 1116999920173121560) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115557187765) (lf 1080989265364287516) (lf 106115557187765) (lf 106115557187765)) (node (lf 9298167940976811278492) (lf 6936768480020026228744) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224522429) (lf 130849266335814) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 15503515783) (lf 900827139535339566) (lf 15503515783) (lf 15503515783)) (node (lf 106115557171377) (lf 8265042170506912530496) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676963) (lf 1062946278478807088) (lf 15906676963) (lf 15906676963)) (lf 9482770506747171700928))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 31339370061833) (lf 131954482987054) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115288670369) (lf 9298167925027583557696) (lf 106115288670369) (lf 106115288670369)) (node (lf 16443547845) (lf 103363488907324) (lf 16443547845) (lf 16443547845))) (node (node (lf 11879587985) (lf 3440961) (lf 11879587985) (lf 11879587985)) (node (lf 35737416622121) (lf 1035951072684589152) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832738501) (lf 9396215878) (lf 14832738501) (lf 14832738501)) (node (lf 1957999) (lf 999883785980477466) (lf 1957999) (lf 1957999))) (node (node (lf 12416458905) (lf 3252619) (lf 12416458905) (lf 12416458905)) (node (lf 4362543157) (lf 131956697333860) (lf 4362543157) (lf 4362543157)) (node (lf 16711868629) (lf 135802840023108) (lf 16711868629) (lf 16711868629)) (node (lf 991351) (lf 1062946276331094064) (lf 991351) (lf 991351))) (node (node (lf 14966841503) (lf 878296495806578716) (lf 14966841503) (lf 14966841503)) (node (lf 139100906021045) (lf 1117024659453181980) (lf 139100906021045) (lf 139100906021045)) (node (lf 69825498701915) (lf 8191147077034557440008) (lf 69825498701915) (lf 69825498701915)) (node (lf 9445872513900345131228) (lf 1153042459476590662) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4765048839) (lf 3244315) (lf 4765048839) (lf 4765048839)) (node (lf 15704998060) (lf 878307492936286266) (lf 15704998060) (lf 15704998060)) (node (lf 1728707) (lf 1144046260170244168) (lf 1728707) (lf 1728707)) (node (lf 6913040425) (lf 129751768203334) (lf 6913040425) (lf 6913040425))) (node (node (lf 14295474323) (lf 3260747) (lf 14295474323) (lf 14295474323)) (node (lf 97318390276241) (lf 1144040762276560998) (lf 97318390276241) (lf 97318390276241)) (node (lf 1958095) (lf 140754065391744) (lf 1958095) (lf 1958095)) (node (lf 9372026984762365821102) (lf 8707709967489032486944) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 981886983818403986) (lf 3383707) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 16711688377) (lf 9150296715071022415900) (lf 16711688377) (lf 16711688377)) (node (lf 16711950489) (lf 130853897093190) (lf 16711950489) (lf 16711950489)) (node (lf 2056315) (lf 8781532987974186729532) (lf 2056315) (lf 2056315))) (node (node (lf 10625756967207516225560) (lf 878297595452440606) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 9298023808194401632412) (lf 1080987066475216926) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9371954918371161194702) (lf 9445615746041636225032) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985919) (lf 1153052355081388112) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 92919001391241) (lf 3457327) (lf 92919001391241) (lf 92919001391241)) (node (lf 15906250925) (lf 1035935129564659776) (lf 15906250925) (lf 15906250925)) (node (lf 98531217785703672605851654) (lf 1144050660901109880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8255299691) (lf 1153052355886841966) (lf 8255299691) (lf 8255299691))) (node (node (lf 5838725143) (lf 3490135) (lf 5838725143) (lf 5838725143)) (node (lf 417811) (lf 810734804009386014) (lf 417811) (lf 417811)) (node (lf 64327672045637) (lf 1112492473865175088) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056437) (lf 990879885126402080) (lf 2056437) (lf 2056437))) (node (node (lf 121506572230797) (lf 107215269789760) (lf 121506572230797) (lf 121506572230797)) (node (lf 16845889723) (lf 7895990175650529263644) (lf 16845889723) (lf 16845889723)) (node (lf 14832853147) (lf 720652915320291336) (lf 14832853147) (lf 14832853147)) (node (lf 2072701) (lf 8707863105269526151228) (lf 2072701) (lf 2072701))) (node (node (lf 106113677861009) (lf 878307491728326696) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575583) (lf 8264979109117012951084) (lf 12953575583) (lf 12953575583)) (node (lf 70925010214945) (lf 720660612170121242) (lf 70925010214945) (lf 70925010214945)) (lf 70927023808577))) (node (node (node (lf 918828892453732493) (lf 3506487) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450159) (lf 963886881576763476) (lf 1450159) (lf 1450159)) (node (lf 745551) (lf 1062924286098300936) (lf 745551) (lf 745551)) (node (lf 1639378441399517228) (lf 7231970438291049119770) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1261038683667218440) (lf 3309929) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 93696104730989123072213014) (lf 1035933477075992640) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1745093) (lf 882808893070671932) (lf 1745093) (lf 1745093)) (node (lf 8389566549) (lf 8781496952580097933360) (lf 8389566549) (lf 8389566549))) (node (node (lf 52229017165851) (lf 878297595049787416) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221912093) (lf 1080980469271134236) (lf 35738221912093) (lf 35738221912093)) (node (lf 12839492374438441811996) (lf 8707556831907562078216) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224768237) (lf 1153029265336959044) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15302295720) (lf 1008913530458210348) (lf 15302295720) (lf 15302295720)) (node (lf 70922862469153) (lf 1080969475765305396) (lf 70922862469153) (lf 70922862469153)) (node (lf 7181475939) (lf 990879888347725856) (lf 7181475939) (lf 7181475939)) (lf 141304224751857)))) (node (node (node (node (lf 155655) (lf 3383707) (lf 155655) (lf 155655)) (node (lf 10920724719606218145800) (lf 878304193998700596) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 7121298999747529801888) (lf 1144046259633373248) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6913024071) (lf 1071960074803331132) (lf 6913024071) (lf 6913024071))) (node (node (lf 97317584773257) (lf 3195205) (lf 97317584773257) (lf 97317584773257)) (node (lf 1369129474381430824) (lf 1117015865977405536) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 14832738445) (lf 16577036368) (lf 14832738445) (lf 14832738445)) (node (lf 13503584176538450182222) (lf 8781713113267584204826) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 85231410240267290920763402) (lf 3449251) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4362543145) (lf 1144040758854008934) (lf 4362543145) (lf 4362543145)) (node (lf 15101255833) (lf 1112511166905303108) (lf 15101255833) (lf 15101255833)) (node (lf 2040055) (lf 8781641067768174051376) (lf 2040055) (lf 2040055))) (node (node (lf 35736342749213) (lf 878307490923020316) (lf 35736342749213) (lf 35736342749213)) (node (lf 106115557138605) (lf 9372062967922403770396) (lf 106115557138605) (lf 106115557138605)) (node (lf 69825364451415) (lf 7231970428395444469768) (lf 69825364451415) (lf 69825364451415)) (node (lf 9335178535360133824700) (lf 1071986461069115462) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1237127) (lf 3490077) (lf 1237127) (lf 1237127)) (node (lf 1450157) (lf 1008913531397734458) (lf 1450157) (lf 1450157)) (node (lf 11953940565910847266882) (lf 1080990368768245846) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8121000009) (lf 122055186694224) (lf 8121000009) (lf 8121000009))) (node (node (lf 14295670937) (lf 3211601) (lf 14295670937) (lf 14295670937)) (node (lf 132503030833297) (lf 1135043458626453624) (lf 132503030833297) (lf 132503030833297)) (node (lf 184723389923400) (lf 882803943590625306) (lf 184723389923400) (lf 184723389923400)) (node (lf 141303419363505) (lf 882793493264105504) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 51129505521691) (lf 3539327) (lf 51129505521691) (lf 51129505521691)) (node (lf 1531963) (lf 7822176177757792567324) (lf 1531963) (lf 1531963)) (node (lf 1117015867253227672) (lf 120958292295760) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 8389615675) (lf 999902477678067772) (lf 8389615675) (lf 8389615675))) (node (node (lf 123705863954589) (lf 900827138461597726) (lf 123705863954589) (lf 123705863954589)) (node (lf 4362592315) (lf 1080958479843557416) (lf 4362592315) (lf 4362592315)) (node (lf 9371954918370892693662) (lf 1062924286098456584) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 140204578824415))) (node (node (node (lf 756688309946753158) (lf 3260721) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 12684992653) (lf 1144021520621748288) (lf 12684992653) (lf 12684992653)) (node (lf 4899528773) (lf 76974941724680) (lf 4899528773) (lf 4899528773)) (node (lf 1941739) (lf 720660607472500762) (lf 1941739) (lf 1941739))) (node (node (lf 14429659287) (lf 3244381) (lf 14429659287) (lf 14429659287)) (node (lf 1482805) (lf 864785696119324716) (lf 1482805) (lf 1482805)) (node (lf 1531287650685304900) (lf 98418102419504) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023651) (lf 1153009474127659040) (lf 2023651) (lf 2023651))) (node (node (lf 14832378013) (lf 123158389719136) (lf 14832378013) (lf 14832378013)) (node (lf 35738222026805) (lf 8264979100320919928860) (lf 35738222026805) (lf 35738222026805)) (node (lf 14698569883) (lf 76974941323272) (lf 14698569883) (lf 14698569883)) (node (lf 70926889558125) (lf 9445795918614033694780) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 7084274890716363292816) (lf 1008913530189774888) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 17114325179) (lf 9298023798844391161900) (lf 17114325179) (lf 17114325179)) (node (lf 15101321437) (lf 84671791153178) (lf 15101321437) (lf 15101321437)) (lf 70926889394241))) (node (node (node (lf 11745353873) (lf 3440955) (lf 11745353873) (lf 11745353873)) (node (lf 12819243183) (lf 131955624009812) (lf 12819243183) (lf 12819243183)) (node (lf 12175328519692063621130) (lf 87970325880864) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 139104396091621) (lf 8781496940485470027802) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268893321) (lf 3260781) (lf 10268893321) (lf 10268893321)) (node (lf 1515671) (lf 1008916277358231624) (lf 1515671) (lf 1515671)) (node (lf 16443482325) (lf 103366106153020) (lf 16443482325) (lf 16443482325)) (node (lf 7852433461) (lf 8117450194722365145136) (lf 7852433461) (lf 7852433461))) (node (node (lf 10805829787) (lf 954870333587488792) (lf 10805829787) (lf 10805829787)) (node (lf 68723570810909) (lf 9150548916650155622428) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890863261) (lf 7231844327605877866504) (lf 123709890863261) (lf 123709890863261)) (node (lf 139105067180221) (lf 8707863109667572662340) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6912548903) (lf 131952938606636) (lf 6912548903) (lf 6912548903)) (node (lf 96718788228421268019740704) (lf 8265006138411358617658) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1053968771944571074) (lf 1153009474933358624) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 141304224686273)))) (node (node (node (node (lf 1597575) (lf 3326217) (lf 1597575) (lf 1597575)) (node (lf 11879653513) (lf 963877534721294388) (lf 11879653513) (lf 11879653513)) (node (lf 9445602264933327044768) (lf 9298167929425630068808) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 61029808365639) (lf 990899679557025860) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1237139) (lf 3342661) (lf 1237139) (lf 1237139)) (node (lf 132503030849709) (lf 131956697751652) (lf 132503030849709) (lf 132503030849709)) (node (lf 5436465223) (lf 129751768203315) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 8117360113933724549152) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 85232590957989897410068490) (lf 3187075) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 8120639529) (lf 9150395792063801491480) (lf 8120639529) (lf 8120639529)) (node (lf 15101239497) (lf 12013142086) (lf 15101239497) (lf 15101239497)) (node (lf 2039929) (lf 8781713125362212110384) (lf 2039929) (lf 2039929))) (node (node (lf 53330676293663) (lf 1008913529384468508) (lf 53330676293663) (lf 53330676293663)) (node (lf 139101174472877) (lf 1080958479172468766) (lf 139101174472877) (lf 139101174472877)) (node (lf 105785658228184424664121374) (lf 8191201120230085984264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 69827243663455) (lf 1062970465587003472) (lf 69827243663455) (lf 69827243663455)))) (node (node (node (lf 9740061028098481635332) (lf 3211553) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1548461) (lf 1116999922454822970) (lf 1548461) (lf 1548461)) (node (lf 125908377215173) (lf 1117024664016584800) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621351947657871400) (lf 999920072951316572) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 954862087519273106) (lf 3342673) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132504104607889) (lf 131951597060120) (lf 132504104607889) (lf 132504104607889)) (node (lf 6107603027) (lf 882803943993278496) (lf 6107603027) (lf 6107603027)) (node (lf 1153054011731837104) (lf 8781532972581023940640) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10805813403) (lf 107212585435160) (lf 10805813403) (lf 10805813403)) (node (lf 94905178124558541550665754) (lf 8486258964412544385052) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 135805524607056) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 990895278289190972) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910161) (lf 1026927928028200990) (lf 106113677910161) (lf 106113677910161)) (node (lf 4228341807) (lf 1080989266169593896) (lf 4228341807) (lf 4228341807)) (node (lf 70925010329693) (lf 999873890375827464) (lf 70925010329693) (lf 70925010329693)) (lf 9445881521099733975230))) (node (node (node (lf 221195) (lf 3391797) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1026930679290298440) (lf 1433647) (lf 1433647)) (node (lf 4899528713) (lf 806241099449761800) (lf 4899528713) (lf 4899528713)) (node (lf 1925347) (lf 8781370839695903424538) (lf 1925347) (lf 1925347))) (node (node (lf 14429708439) (lf 3211615) (lf 14429708439) (lf 14429708439)) (node (lf 1515701) (lf 900818891184865332) (lf 1515701) (lf 1515701)) (node (lf 1745107) (lf 135801497845808) (lf 1745107) (lf 1745107)) (node (lf 1859763) (lf 9445723845626832846880) (lf 1859763) (lf 1859763))) (node (node (lf 12684861581) (lf 16107307075) (lf 12684861581) (lf 12684861581)) (node (lf 33539064504365) (lf 9298023790048298139676) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725987057749) (lf 1062926487001071624) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329366109) (lf 999906875724578884) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8265006124671624741008) (lf 131954482937896) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1581121) (lf 1135039059036438572) (lf 1581121) (lf 1581121)) (node (lf 15101321377) (lf 1062934183850901530) (lf 15101321377) (lf 15101321377)) (lf 141304359002353))) (node (node (node (lf 113261375783046) (lf 3178813) (lf 113261375783046) (lf 113261375783046)) (node (lf 1564847) (lf 1008923977362178134) (lf 1564847) (lf 1564847)) (node (lf 1925325) (lf 98418102992944) (lf 1925325) (lf 1925325)) (node (lf 132507057627309) (lf 8117450182627737239578) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10805780617) (lf 3285391) (lf 10805780617) (lf 10805780617)) (node (lf 1466519) (lf 131955623592020) (lf 1466519) (lf 1466519)) (node (lf 12618104422856248672278) (lf 1153024867290284083) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16712114357) (lf 96762392526896) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326807) (lf 1035935126880305176) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919622172) (lf 9150593952646429409308) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 9298167940976811344076) (lf 8191075019440519381000) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304224719037) (lf 120952453726278) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 15503532199) (lf 878300895061114926) (lf 15503532199) (lf 15503532199)) (node (lf 106115691323553) (lf 9371846811632964010042) (lf 106115691323553) (lf 106115691323553)) (node (lf 7852564549) (lf 96766419140656) (lf 7852564549) (lf 7852564549)) (lf 141303956119745)))) (node (node (node (node (lf 1105927) (lf 3490073) (lf 1105927) (lf 1105927)) (node (lf 15772115119) (lf 131954483036212) (lf 15772115119) (lf 15772115119)) (node (lf 581699) (lf 1080990367828721736) (lf 581699) (lf 581699)) (node (lf 135255904018598) (lf 1153029266142658628) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 14161207443) (lf 3293511) (lf 14161207443) (lf 14161207443)) (node (lf 106114751783057) (lf 131956831207435) (lf 106114751783057) (lf 106114751783057)) (node (lf 7449731143) (lf 130851279847475) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 9445525687243228184608) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 120409073901723) (lf 3416479) (lf 120409073901723) (lf 120409073901723)) (node (lf 12416622745) (lf 6198817663272125448220) (lf 12416622745) (lf 12416622745)) (node (lf 14295834777) (lf 129749620408371) (lf 14295834777) (lf 14295834777)) (node (lf 17249018101) (lf 882808886426894396) (lf 17249018101) (lf 17249018101))) (node (node (lf 53330676293657) (lf 1116999920441557020) (lf 53330676293657) (lf 53330676293657)) (node (lf 139100905971869) (lf 8486403080700132130846) (lf 139100905971869) (lf 139100905971869)) (node (lf 140202833862815) (lf 882780298453483528) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711701987074490430) (lf 1071978764487606352) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 9740205152083657170948) (lf 3326241) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 15906349229) (lf 954870336271843392) (lf 15906349229) (lf 15906349229)) (node (lf 1026937276964839618) (lf 1117024664285020260) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449976939) (lf 1062971567246245982) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237015) (lf 3539285) (lf 1237015) (lf 1237015)) (node (lf 8855301943827497287824) (lf 1008892088102420508) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 14698569875) (lf 87968916832288) (lf 14698569875) (lf 14698569875)) (node (lf 1007733) (lf 999887084515278880) (lf 1007733) (lf 1007733))) (node (node (lf 10537361549) (lf 107213927612460) (lf 10537361549) (lf 10537361549)) (node (lf 12685107355) (lf 7379472334386467536924) (lf 12685107355) (lf 12685107355)) (node (lf 6376087579) (lf 140754065293392) (lf 6376087579) (lf 6376087579)) (node (lf 17114816731) (lf 1153024867290447932) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863938201) (lf 1135014319085289502) (lf 123705863938201) (lf 123705863938201)) (node (lf 8523341871) (lf 7084360466799689891884) (lf 8523341871) (lf 8523341871)) (node (lf 70925010329633) (lf 8781641045777941495816) (lf 70925010329633) (lf 70925010329633)) (lf 70927023841401))) (node (node (node (lf 112711552966797) (lf 3522869) (lf 112711552966797) (lf 112711552966797)) (node (lf 11142328850567662002214) (lf 1135017070347386952) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436416009) (lf 98415418146824) (lf 5436416009) (lf 5436416009)) (node (lf 68726792478765) (lf 792718202181648410) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 18143619768329) (lf 3490145) (lf 18143619768329) (lf 18143619768329)) (node (lf 516153) (lf 1144013271063314484) (lf 516153) (lf 516153)) (node (lf 14832804037) (lf 999897535378866224) (lf 14832804037) (lf 14832804037)) (node (lf 8121131109) (lf 7231970450385677025328) (lf 8121131109) (lf 8121131109))) (node (node (lf 8117414157133615939724) (lf 139651064135806) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 68723570860061) (lf 9150485866255372320796) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441861204) (lf 6493947543058389352456) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 114852675792889672658288700) (lf 990899676335702084) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15369412777) (lf 878300894926897196) (lf 15369412777) (lf 15369412777)) (node (lf 35738222010417) (lf 8264979113515059462196) (lf 35738222010417) (lf 35738222010417)) (node (lf 141302345474209) (lf 846764700271607840) (lf 141302345474209) (lf 141302345474209)) (lf 141304358969569))) (node (node (node (lf 10805715085) (lf 3326269) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1117010368419266646) (lf 16040583343) (lf 16040583343)) (node (lf 1794243) (lf 107764153155652) (lf 1794243) (lf 1794243)) (node (lf 8855504637150434525356) (lf 1062934181703106586) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1253513) (lf 3391859) (lf 1253513) (lf 1253513)) (node (lf 1368215) (lf 1035951069262037088) (lf 1368215) (lf 1368215)) (node (lf 14967038103) (lf 107756837699635) (lf 14967038103) (lf 14967038103)) (node (lf 16443547861) (lf 1071953475719970864) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671579287) (lf 1135014318682636312) (lf 10671579287) (lf 10671579287)) (node (lf 106115557187757) (lf 9150611967044938924060) (lf 106115557187757) (lf 106115557187757)) (node (lf 9298154428528259072156) (lf 7231916385199915925512) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139104664527069) (lf 140746078945350) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1035923583082487942) (lf 954870335063883822) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 106115557171361) (lf 1080973874617188416) (lf 106115557171361) (lf 106115557171361)) (node (lf 15369789637) (lf 1071953477733564464) (lf 15369789637) (lf 15369789637)) (lf 9482770506747171569856))))) (node (node (node (node (node (lf 155653) (lf 3416479) (lf 155653) (lf 155653)) (node (lf 3825606697) (lf 1116999921649516590) (lf 3825606697) (lf 3825606697)) (node (lf 141300197695665) (lf 1080989267780206656) (lf 141300197695665) (lf 141300197695665)) (node (lf 1099008066820260036) (lf 990895281510514748) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 88520417976457) (lf 3522881) (lf 88520417976457) (lf 88520417976457)) (node (lf 35737416605737) (lf 131956428505099) (lf 35737416605737) (lf 35737416605737)) (node (lf 15906480325) (lf 16577036358) (lf 15906480325) (lf 15906480325)) (node (lf 69826438324327) (lf 1062934181703188506) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12416393353) (lf 3375481) (lf 12416393353) (lf 12416393353)) (node (lf 3825639465) (lf 131956831551590) (lf 3825639465) (lf 3825639465)) (node (lf 14430150809) (lf 990899676335603763) (lf 14430150809) (lf 14430150809)) (node (lf 1040503) (lf 1071953475720052784) (lf 1040503) (lf 1040503))) (node (node (lf 8191210140627843104918) (lf 878297595318222876) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103916399599773) (lf 1135039057962696732) (lf 103916399599773) (lf 103916399599773)) (node (lf 69825498701911) (lf 8707655911099364409352) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445872513900345131196) (lf 1062971565098647622) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 1122439) (lf 3277083) (lf 1122439) (lf 1122439)) (node (lf 15704998062) (lf 900827140340645946) (lf 15704998062) (lf 15704998062)) (node (lf 1859779) (lf 9372081006510169096264) (lf 1859779) (lf 1859779)) (node (lf 8121016393) (lf 130851279847494) (lf 8121016393) (lf 8121016393))) (node (node (lf 14295670931) (lf 3293515) (lf 14295670931) (lf 14295670931)) (node (lf 132503030833321) (lf 136355549569144) (lf 132503030833321) (lf 132503030833321)) (node (lf 53331750412361) (lf 806232304564568090) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 8781496943784004911136) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983952621714) (lf 3408255) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12416524441) (lf 9371657643955939688476) (lf 12416524441) (lf 12416524441)) (node (lf 16711753881) (lf 135805658841158) (lf 16711753881) (lf 16711753881)) (node (lf 8523849851) (lf 9445615774628938547260) (lf 8523849851) (lf 8523849851))) (node (node (lf 10625756967207516209176) (lf 878300893987373086) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298010295745849426076) (lf 1080990365010149406) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8265145767599913156766) (lf 74772159971336) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887647) (lf 9445732885811436437596) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 110511187435657) (lf 3178801) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511117) (lf 131954483134528) (lf 103915728511117) (lf 103915728511117)) (node (lf 98531217821735768159698950) (lf 1144052859924365436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040960235) (lf 6493974574551758274586) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893331) (lf 3539287) (lf 10268893331) (lf 10268893331)) (node (lf 1482931) (lf 1035914785378320414) (lf 1482931) (lf 1482931)) (node (lf 12544308438262509879364) (lf 882803945067020336) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007267) (lf 999887084515360800) (lf 2007267) (lf 2007267))) (node (node (lf 121508719730843) (lf 109964250185800) (lf 121508719730843) (lf 121508719730843)) (node (lf 16845856923) (lf 8264925057125391384604) (lf 16845856923) (lf 16845856923)) (node (lf 14967070931) (lf 792710509358350344) (lf 14967070931) (lf 14967070931)) (node (lf 70926889607277) (lf 8781650081564498575420) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123705863905425) (lf 900827139132686376) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114341567) (lf 9297996777246626889772) (lf 17114341567) (lf 17114341567)) (node (lf 12987084341976450695200) (lf 792718206208180250) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70927023611969))) (node (node (node (lf 112161730035853) (lf 3522871) (lf 112161730035853) (lf 112161730035853)) (node (lf 16040468655) (lf 1008922877850550356) (lf 16040468655) (lf 16040468655)) (node (lf 876623) (lf 1062924286836965384) (lf 876623) (lf 876623)) (node (lf 13429788191944845590572) (lf 846761397039104026) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10330428900450345598984) (lf 3178861) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515699) (lf 131954281414720) (lf 1515699) (lf 1515699)) (node (lf 2007253) (lf 1112496872717058108) (lf 2007253) (lf 2007253)) (node (lf 8389566517) (lf 9445579739234849751088) (lf 8389566517) (lf 8389566517))) (node (node (lf 86441664369572614550798358) (lf 878300893584719896) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311917) (lf 9150539909450900865052) (lf 68723839311917) (lf 68723839311917)) (node (lf 139103053766813) (lf 8781343808202534502408) (lf 139103053766813) (lf 139103053766813)) (node (lf 141304224768221) (lf 8191345268403510935620) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 15302295724) (lf 1026927928967725100) (lf 15302295724) (lf 15302295724)) (node (lf 96718788228421268288241712) (lf 9298023803242437673012) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7181492323) (lf 999887087602483232) (lf 7181492323) (lf 7181492323)) (lf 141304224751841)))) (node (node (node (node (lf 548871) (lf 3178761) (lf 548871) (lf 548871)) (node (lf 11879653543) (lf 878307492533633076) (lf 11879653543) (lf 11879653543)) (node (lf 9445602264933595545776) (lf 9371900862525073948744) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449927751) (lf 1153024868096147516) (lf 7449927751) (lf 7449927751))) (node (node (lf 792721505079361672) (lf 3227973) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1369129474381414440) (lf 1135030264486920288) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15906480269) (lf 120958292688988) (lf 15906480269) (lf 15906480269)) (node (lf 13503516619794991923246) (lf 7231916398394055458848) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 85232590831888008332066826) (lf 3473785) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4362543129) (lf 136355549151352) (lf 4362543129) (lf 4362543129)) (node (lf 16711868617) (lf 1062957276212330564) (lf 16711868617) (lf 16711868617)) (node (lf 2089207) (lf 9445723854422925869104) (lf 2089207) (lf 2089207))) (node (node (lf 53328528793629) (lf 900827138327379996) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115557138589) (lf 9372080982320913285148) (lf 106115557138589) (lf 106115557138589)) (node (lf 69825364418591) (lf 846751501434454024) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872510601273245884) (lf 1153051255569743942) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1368199) (lf 3440927) (lf 1368199) (lf 1368199)) (node (lf 12685025453) (lf 1026927929907249210) (lf 12685025453) (lf 12685025453)) (node (lf 11953868501719538221060) (lf 9150621006130030886998) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8120999977) (lf 129751768203344) (lf 8120999977) (lf 8120999977))) (node (node (lf 14295670941) (lf 3244369) (lf 14295670941) (lf 14295670941)) (node (lf 106114751733905) (lf 1144050657881211000) (lf 106114751733905) (lf 106114751733905)) (node (lf 184724396580942) (lf 98416626106394) (lf 184724396580942) (lf 184724396580942)) (node (lf 141303419347121) (lf 8117450185926272122912) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 51131384569883) (lf 3211649) (lf 51131384569883) (lf 51131384569883)) (node (lf 34638710399003) (lf 7895963154052764991516) (lf 34638710399003) (lf 34638710399003)) (node (lf 1117010369560772760) (lf 122057803939920) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 8523833451) (lf 1062952873400778812) (lf 8523833451) (lf 8523833451))) (node (node (lf 88521357598865) (lf 954870333990141982) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362592303) (lf 1080969474959999016) (lf 4362592303) (lf 4362592303)) (node (lf 9371950412022486253726) (lf 1071931485487415304) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 140203773386943))) (node (node (node (lf 900803498022609030) (lf 3309873) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 15906349229) (lf 954873085252239432) (lf 15906349229) (lf 15906349229)) (node (lf 40136939708425) (lf 135799082385416) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943843) (lf 720660608143589402) (lf 16040943843) (lf 16040943843))) (node (node (lf 10671546515) (lf 3277149) (lf 10671546515) (lf 10671546515)) (node (lf 11363716799950966136882) (lf 131952939237420) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1531287651155091524) (lf 96765009772592) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 2056419) (lf 8191345248612301635616) (lf 2056419) (lf 2056419))) (node (node (lf 103914654638221) (lf 125357412974692) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 1080966175619760156) (lf 35738222026797) (lf 35738222026797)) (node (lf 16846119067) (lf 76974941405192) (lf 16846119067) (lf 16846119067)) (node (lf 70926889492573) (lf 9445804925813288452156) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 8264866511433774596240) (lf 1026927928699289640) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12819226783) (lf 1080973873275011116) (lf 12819226783) (lf 12819226783)) (node (lf 141302345490653) (lf 84671791235098) (lf 141302345490653) (lf 141302345490653)) (lf 70926620958785))) (node (node (node (lf 13892968593) (lf 3473723) (lf 13892968593) (lf 13892968593)) (node (lf 131404458762415) (lf 1117009268907638868) (lf 131404458762415) (lf 131404458762415)) (node (lf 1695949) (lf 98417029251104) (lf 1695949) (lf 1695949)) (node (lf 132507057823949) (lf 9445579727140221845530) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 1253527) (lf 3309933) (lf 1253527) (lf 1253527)) (node (lf 2023609) (lf 1035937875122503752) (lf 2023609) (lf 2023609)) (node (lf 1761367) (lf 135802303152188) (lf 1761367) (lf 1761367)) (node (lf 16980582645) (lf 8707746005082144538672) (lf 16980582645) (lf 16980582645))) (node (node (lf 105014166282395) (lf 963877532842246168) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570745373) (lf 9371909845535072895004) (lf 68723570745373) (lf 68723570745373)) (node (lf 139103322218653) (lf 720650711867850760) (lf 139103322218653) (lf 139103322218653)) (node (lf 139105067049149) (lf 8781650085962545086532) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6912598055) (lf 131954482970668) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228420168508112928) (lf 1080969476167958586) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 1876069) (lf 846773496364630064) (lf 1876069) (lf 1876069)) (lf 141304224555201)))) (node (node (node (node (lf 1597587) (lf 3375385) (lf 1597587) (lf 1597587)) (node (lf 12416524425) (lf 1008913530995081268) (lf 12416524425) (lf 12416524425)) (node (lf 9445602263833815416992) (lf 9371954905720602493000) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 135255904018658) (lf 999906878811783236) (lf 135255904018658) (lf 135255904018658))) (node (node (lf 1269907) (lf 3162439) (lf 1269907) (lf 1269907)) (node (lf 106114751783081) (lf 1117018065000661092) (lf 106114751783081) (lf 106114751783081)) (node (lf 6376005711) (lf 129754385711212) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 8191147090228696973344) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639513) (lf 1080973871932833816) (lf 8120639513) (lf 8120639513)) (node (lf 16711950549) (lf 16576544838) (lf 16711950549) (lf 16711950549)) (node (lf 8658034805) (lf 9445795912016963928112) (lf 8658034805) (lf 8658034805))) (node (node (lf 35736342732825) (lf 1026927927893983260) (lf 35736342732825) (lf 35736342732825)) (node (lf 139101174472861) (lf 7379508364282998194206) (lf 139101174472861) (lf 139101174472861)) (node (lf 123710025195735) (lf 8707709954294892953608) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711704186634747998) (lf 1071977664975962192) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9740205143286557491204) (lf 3244321) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1417357) (lf 1135014320964337722) (lf 1417357) (lf 1417357)) (node (lf 954875284611965122) (lf 1135039062526099552) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1621361843396739112) (lf 1062970467734618204) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 116560313385106) (lf 3375445) (lf 116560313385106) (lf 116560313385106)) (node (lf 7084346957107568115856) (lf 756690508969213980) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14430150867) (lf 135800424022048) (lf 14430150867) (lf 14430150867)) (node (lf 140753663541424) (lf 9445615759235775758368) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 88521223397517) (lf 107212853870620) (lf 88521223397517) (lf 88521223397517)) (node (lf 11585104751532957909018) (lf 1080956280014962716) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6376104027) (lf 130853897093200) (lf 6376104027) (lf 6376104027)) (node (lf 16980599003) (lf 999902477678149692) (lf 16980599003) (lf 16980599003))) (node (node (lf 123705863954577) (lf 1035935127282958366) (lf 123705863954577) (lf 123705863954577)) (node (lf 4228341791) (lf 1080990365681238056) (lf 4228341791) (lf 4228341791)) (node (lf 53332690051105) (lf 1062924286098538504) (lf 53332690051105) (lf 53332690051105)) (lf 9445881518900173848766))) (node (node (node (lf 95118293082253) (lf 3424565) (lf 95118293082253) (lf 95118293082253)) (node (lf 61027123601455) (lf 1035937878545055816) (lf 61027123601455) (lf 61027123601455)) (node (lf 5436416069) (lf 98415418064904) (lf 5436416069) (lf 5436416069)) (node (lf 2056427) (lf 6936768489915630878746) (lf 2056427) (lf 2056427))) (node (node (lf 14429642887) (lf 3318163) (lf 14429642887) (lf 14429642887)) (node (lf 1548469) (lf 954862086713409588) (lf 1548469) (lf 1548469)) (node (lf 121510330785989) (lf 990888681219186736) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 8781650066171335786528) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832345229) (lf 16107724944) (lf 14832345229) (lf 14832345229)) (node (lf 33539064504349) (lf 8412616103305648078876) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555767837) (lf 1071933686255829000) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 1062957271447289924) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8265006124671490523280) (lf 1116999921246863400) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738356260913) (lf 9150422825756193669166) (lf 35738356260913) (lf 35738356260913)) (node (lf 141302345490593) (lf 1071941383105658906) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002337))) (node (node (node (lf 113261375897744) (lf 3195197) (lf 113261375897744) (lf 113261375897744)) (node (lf 16040583343) (lf 1026938375871692886) (lf 16040583343) (lf 16040583343)) (node (lf 1695939) (lf 135801498337328) (lf 1695939) (lf 1695939)) (node (lf 139104127590573) (lf 8707745992987516633114) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12416458905) (lf 3309935) (lf 12416458905) (lf 12416458905)) (node (lf 1564839) (lf 1035945571703898198) (lf 1564839) (lf 1564839)) (node (lf 12618104419007622332438) (lf 1153024870713393212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549861) (lf 990888681219342384) (lf 16980549861) (lf 16980549861))) (node (node (lf 12819112095) (lf 131951596429336) (lf 12819112095) (lf 12819112095)) (node (lf 95509714816837451367415836) (lf 9371954881531346681884) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 8265136760400524181660) (lf 8707583853505326350344) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224653533) (lf 122052099571782) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11745419399) (lf 878304193596047406) (lf 11745419399) (lf 11745419399)) (node (lf 141300197744817) (lf 1080987068354265146) (lf 141300197744817) (lf 141300197744817)) (node (lf 13134604257418382426180) (lf 990888684440748080) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141303419248833)))) (node (node (node (node (lf 1543577607) (lf 3522841) (lf 1543577607) (lf 1543577607)) (node (lf 12483674284) (lf 1116999922052169780) (lf 12483674284) (lf 12483674284)) (node (lf 680003) (lf 9371981927318366765128) (lf 680003) (lf 680003)) (node (lf 1108016365720846502) (lf 9395896390) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 10537345171) (lf 3162443) (lf 10537345171) (lf 10537345171)) (node (lf 132504104607919) (lf 131956831969382) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449862223) (lf 130853897338990) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 7231970441589584003104) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 837756402579759250) (lf 3441021) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16711622837) (lf 7895918118056491204636) (lf 16711622837) (lf 16711622837)) (node (lf 16711852185) (lf 129754385449030) (lf 16711852185) (lf 16711852185)) (node (lf 16712114361) (lf 8117450201319434911804) (lf 16712114361) (lf 16712114361))) (node (node (lf 10625612834976808796184) (lf 1135014318951071772) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905906333) (lf 9371846796239801221150) (lf 139100905906333) (lf 139100905906333)) (node (lf 140202699612375) (lf 882780299124572168) (lf 140202699612375) (lf 140202699612375)) (node (lf 115457101795695841518534718) (lf 1153043558988234832) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 84122371432583) (lf 3457321) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218125) (lf 963877535526600768) (lf 15906218125) (lf 15906218125)) (node (lf 56630687899719) (lf 1117024664419237990) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315742819) (lf 1071978766501003358) (lf 7315742819) (lf 7315742819))) (node (node (lf 2080579607) (lf 3359063) (lf 2080579607) (lf 2080579607)) (node (lf 8855301943827363070096) (lf 1026906486611935260) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 8043744303020015894674) (lf 135800424103968) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958547) (lf 1062937480237989920) (lf 958547) (lf 958547))) (node (node (lf 12684861595) (lf 107214061830190) (lf 12684861595) (lf 12684861595)) (node (lf 16845873339) (lf 8264916049926136627228) (lf 16845873339) (lf 16845873339)) (node (lf 14967087323) (lf 1112511168515915868) (lf 14967087323) (lf 14967087323)) (node (lf 17114816699) (lf 8707854098070271393852) (lf 17114816699) (lf 17114816699))) (node (node (lf 106113677893777) (lf 1144021518340046878) (lf 106113677893777) (lf 106113677893777)) (node (lf 8523341855) (lf 8264952087519248678956) (lf 8523341855) (lf 8523341855)) (node (lf 70925010313297) (lf 8707863076682223829000) (lf 70925010313297) (lf 70925010313297)) (lf 70927023841377))) (node (node (node (lf 94568470151309) (lf 3359031) (lf 94568470151309) (lf 94568470151309)) (node (lf 1360147564766552102) (lf 1144024264971190283) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 13490495625) (lf 74774777298952) (lf 13490495625) (lf 13490495625)) (node (lf 68726792429613) (lf 8117360110635189665818) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 31338296188937) (lf 3514795) (lf 31338296188937) (lf 31338296188937)) (node (lf 466967) (lf 1035930178541109306) (lf 466967) (lf 466967)) (node (lf 16443482325) (lf 1062947930162167856) (lf 16443482325) (lf 16443482325)) (node (lf 8121131093) (lf 846773491667009584) (lf 8121131093) (lf 8121131093))) (node (node (lf 1302559) (lf 878287699444989976) (lf 1302559) (lf 1302559)) (node (lf 35738221977645) (lf 9298059818845317169180) (lf 35738221977645) (lf 35738221977645)) (node (lf 12839366271999406669852) (lf 6936669400828223897608) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 114852675792889672121417788) (lf 999906875724660804) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 15369412781) (lf 878304193461829676) (lf 15369412781) (lf 15369412781)) (node (lf 35738221944865) (lf 9297996781644673400884) (lf 35738221944865) (lf 35738221944865)) (node (lf 17248821409) (lf 882793497290637344) (lf 17248821409) (lf 17248821409)) (lf 141304358969537))) (node (node (node (lf 11879456909) (lf 3350935) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 1135024766928781398) (lf 1450033) (lf 1450033)) (node (lf 1925315) (lf 135802840514628) (lf 1925315) (lf 1925315)) (node (lf 9298240007368015970476) (lf 1071941381092065306) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1515673) (lf 3424627) (lf 1515673) (lf 1515673)) (node (lf 2023591) (lf 131956428898400) (lf 2023591) (lf 2023591)) (node (lf 1108007568553951382) (lf 107764152582212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16443547829) (lf 1153018270220599344) (lf 16443547829) (lf 16443547829))) (node (node (lf 12819095707) (lf 1144021517937393688) (lf 12819095707) (lf 12819095707)) (node (lf 106115557187741) (lf 9298185919634883772444) (lf 106115557187741) (lf 106115557187741)) (node (lf 9298167940976408625308) (lf 792708305905909768) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139104664527037) (lf 999920069864292422) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1384489) (lf 1008913530592428078) (lf 1384489) (lf 1384489)) (node (lf 141300197728441) (lf 9298059838636526469184) (lf 141300197728441) (lf 141300197728441)) (node (lf 134706081079493) (lf 1153018271026380848) (lf 134706081079493) (lf 134706081079493)) (lf 9482770506746634698944))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 3288670217) (lf 1135014320159031342) (lf 3288670217) (lf 3288670217)) (node (lf 141300197695649) (lf 1117024661869101120) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892455) (lf 999902480765272124) (lf 1892455) (lf 1892455))) (node (node (lf 97316510998665) (lf 3547567) (lf 97316510998665) (lf 97316510998665)) (node (lf 1369121227842879528) (lf 131956428505155) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 13758931085) (lf 12013633616) (lf 13758931085) (lf 13758931085)) (node (lf 61030076833839) (lf 1071941381092147226) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269787) (lf 3408249) (lf 1269787) (lf 1269787)) (node (lf 3825639449) (lf 1117019161089736806) (lf 3825639449) (lf 3825639449)) (node (lf 15101255881) (lf 990899682174271556) (lf 15101255881) (lf 15101255881)) (node (lf 974951) (lf 1153018270220681264) (lf 974951) (lf 974951))) (node (node (lf 1318945) (lf 878300893853155356) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 1144046257217454108) (lf 139100906021037) (lf 139100906021037)) (node (lf 53332690001951) (lf 8781442887394336833544) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445872513900345000124) (lf 1071978764487606342) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3293467) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 954870335869190202) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 1080987070099095636) (lf 1613893) (lf 1613893)) (node (lf 8121016361) (lf 140746884644934) (lf 8121016361) (lf 8121016361))) (node (node (lf 12147990681) (lf 3342667) (lf 12147990681) (lf 12147990681)) (node (lf 106114751766673) (lf 138554572824700) (lf 106114751766673) (lf 106114751766673)) (node (lf 1513262256791076936) (lf 1112477079225761818) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 141303419363565) (lf 9445579730438756728864) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1286173) (lf 3441023) (lf 1286173) (lf 1286173)) (node (lf 16711622825) (lf 6641584557038233780252) (lf 16711622825) (lf 16711622825)) (node (lf 1117015867253227720) (lf 140749501890630) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 8389615723) (lf 103359462293564) (lf 8389615723) (lf 8389615723))) (node (node (lf 88521357631633) (lf 878304192522305566) (lf 88521357631633) (lf 88521357631633)) (node (lf 9298023808193998979228) (lf 9150620975343705309214) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9371954918371161194654) (lf 990866690986786824) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358887615) (lf 8781713149551467921500) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 110512261177481) (lf 3211569) (lf 110512261177481) (lf 110512261177481)) (node (lf 130304812916909) (lf 1116999922857476160) (lf 130304812916909) (lf 130304812916909)) (node (lf 1646665) (lf 76974941167624) (lf 1646665) (lf 1646665)) (node (lf 15906726115) (lf 6936696432321592819738) (lf 15906726115) (lf 15906726115))) (node (node (lf 10671562903) (lf 3178845) (lf 10671562903) (lf 10671562903)) (node (lf 1532083) (lf 900812294115098664) (lf 1532083) (lf 1532083)) (node (lf 1531274456545771588) (lf 1112496871911751728) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 2007219) (lf 1062937480238071840) (lf 2007219) (lf 2007219))) (node (node (lf 10805813389) (lf 116561319952468) (lf 10805813389) (lf 10805813389)) (node (lf 9224227824150620029082) (lf 8264952078723155656732) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16846151899) (lf 846753704886894600) (lf 16846151899) (lf 16846151899)) (node (lf 70926889607261) (lf 9445732868219250393148) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 123708011454617) (lf 954870334661230632) (lf 123708011454617) (lf 123708011454617)) (node (lf 12819325103) (lf 8265006130714777223212) (lf 12819325103) (lf 12819325103)) (node (lf 12987084341976450596896) (lf 846761401736724506) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70926889590881))) (node (node (node (lf 10671497351) (lf 3359035) (lf 10671497351) (lf 10671497351)) (node (lf 11879702695) (lf 1026937276360065108) (lf 11879702695) (lf 11879702695)) (node (lf 647179) (lf 1071931486091722760) (lf 647179) (lf 647179)) (node (lf 1639378441399468076) (lf 846761397710192666) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1261038684137005064) (lf 3195245) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 1564857) (lf 1116998270368809024) (lf 1564857) (lf 1564857)) (node (lf 134705007206597) (lf 103366106071100) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564565) (lf 882802288686039088) (lf 7852564565) (lf 7852564565))) (node (node (lf 10551960982613844549654) (lf 878307490654584856) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 68723839311901) (lf 8265105201110486532124) (lf 68723839311901) (lf 68723839311901)) (node (lf 139103322218709) (lf 6493974564656153624584) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304224768189) (lf 8707854102468317904964) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 1368103) (lf 1035935128222482476) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241696) (lf 9371846808334429126708) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15504023779) (lf 1062937482385784864) (lf 15504023779) (lf 15504023779)) (lf 141304224751809)))) (node (node (node (node (lf 548883) (lf 3211529) (lf 548883) (lf 548883)) (node (lf 11342766217) (lf 900827139937992756) (lf 11342766217) (lf 11342766217)) (node (lf 9445602264933595545760) (lf 9371909869724328706120) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927719) (lf 107761535336516) (lf 7449927719) (lf 7449927719))) (node (node (lf 1204243) (lf 3260741) (lf 1204243) (lf 1204243)) (node (lf 106114751783085) (lf 1144037463741677664) (lf 106114751783085) (lf 106114751783085)) (node (lf 1062970472097415308) (lf 135804451127388) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503584176538181550126) (lf 792721500045443104) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 85232590957989897477251082) (lf 3506553) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8120705081) (lf 138554572406908) (lf 8120705081) (lf 8120705081)) (node (lf 14430052505) (lf 1071964470836232243) (lf 14430052505) (lf 14430052505)) (node (lf 2023655) (lf 8781650074967428808752) (lf 2023655) (lf 2023655))) (node (node (lf 35736342749209) (lf 954870333855924252) (lf 35736342749209) (lf 35736342749209)) (node (lf 139101174472885) (lf 8486258965512056012830) (lf 139101174472885) (lf 139101174472885)) (node (lf 105785658228184424664186958) (lf 846751502105542664) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 2089087) (lf 1153052355081388102) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1122313) (lf 3490079) (lf 1122313) (lf 1122313)) (node (lf 11879686285) (lf 1035935129162006586) (lf 11879686285) (lf 11879686285)) (node (lf 11953940559313576148996) (lf 1080989269927690336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6778593321) (lf 130851279847504) (lf 6778593321) (lf 6778593321))) (node (node (lf 98966516727954) (lf 3260753) (lf 98966516727954) (lf 98966516727954)) (node (lf 132504104607913) (lf 1144052856904466556) (lf 132504104607913) (lf 132504104607913)) (node (lf 184724396580936) (lf 135800021450778) (lf 184724396580936) (lf 184724396580936)) (node (lf 140753663541484) (lf 8191237162221244547104) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 51131384602653) (lf 3309953) (lf 51131384602653) (lf 51131384602653)) (node (lf 67624059232283) (lf 8264898035527627112476) (lf 67624059232283) (lf 67624059232283)) (node (lf 1117015867253129368) (lf 135804584968272) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 8523833403) (lf 1071960072789737532) (lf 8523833403) (lf 8523833403))) (node (node (lf 106113677910169) (lf 963877533244899358) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362592287) (lf 1080973873006575656) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 1152996279988043784) (lf 1843297) (lf 1843297)) (lf 9445881521099734106334))) (node (node (node (lf 900812294115631238) (lf 3326257) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 15906218125) (lf 963880284506996808) (lf 15906218125) (lf 15906218125)) (node (lf 5436416071) (lf 1112473779482869768) (lf 5436416071) (lf 5436416071)) (node (lf 16846282987) (lf 8117288053041151606810) (lf 16846282987) (lf 16846282987))) (node (node (lf 14429642899) (lf 3293533) (lf 14429642899) (lf 14429642899)) (node (lf 1387172460663054386) (lf 837768496401563700) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 14832804051) (lf 135801497763888) (lf 14832804051) (lf 14832804051)) (node (lf 2056403) (lf 8707854082677108604960) (lf 2056403) (lf 2056403))) (node (node (lf 121506840682637) (lf 126456924602470) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026781) (lf 8265006121918684200988) (lf 35738222026781) (lf 35738222026781)) (node (lf 1810525) (lf 990868892963012616) (lf 1810525) (lf 1810525)) (node (lf 70926889492541) (lf 107757508804676) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 8265006124671624773784) (lf 1035935127954047016) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114325167) (lf 1080987067414741036) (lf 17114325167) (lf 17114325167)) (node (lf 123710025212065) (lf 990876589812842522) (lf 123710025212065) (lf 123710025212065)) (lf 14167680482238421270592))) (node (node (node (lf 95668115996806) (lf 3506491) (lf 95668115996806) (lf 95668115996806)) (node (lf 16040468655) (lf 1135023667417153620) (lf 16040468655) (lf 16040468655)) (node (lf 1679555) (lf 87970326437920) (lf 1679555) (lf 1679555)) (node (lf 132507057823917) (lf 882790194058133530) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10805780631) (lf 3342701) (lf 10805780631) (lf 10805780631)) (node (lf 1564851) (lf 131954818285640) (lf 1564851) (lf 1564851)) (node (lf 52232641470535) (lf 1062952873400696883) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114405) (lf 8781532981377116962864) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326811) (lf 1008913529116033048) (lf 122606352326811) (lf 122606352326811)) (node (lf 95507501207548606221221916) (lf 8412724189696705167388) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 121510330736797) (lf 720650712538939400) (lf 121510330736797) (lf 121510330736797)) (node (lf 141304224719085) (lf 8781713136357328388164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745435815) (lf 1116999921515298860) (lf 11745435815) (lf 11745435815)) (node (lf 106115691421857) (lf 9298023806540972556346) (lf 106115691421857) (lf 106115691421857)) (node (lf 6778806341) (lf 882802293383659568) (lf 6778806341) (lf 6778806341)) (lf 141303956250849)))) (node (node (node (node (lf 13020315782) (lf 3408153) (lf 13020315782) (lf 13020315782)) (node (lf 828759099802173576) (lf 1026927929504596020) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1597507) (lf 1080989268317077576) (lf 1597507) (lf 1597507)) (node (lf 1108016365720846502) (lf 1062957273595084868) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1728659) (lf 3211591) (lf 1728659) (lf 1728659)) (node (lf 97318524493969) (lf 1135032463510175844) (lf 97318524493969) (lf 97318524493969)) (node (lf 7449747535) (lf 129751768293484) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 8707655924293503942688) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 120409073885339) (lf 3375485) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953526453) (lf 9371846792941266337816) (lf 12953526453) (lf 12953526453)) (node (lf 15101239449) (lf 120958292295750) (lf 15101239449) (lf 15101239449)) (node (lf 8658034745) (lf 9445804919216218685488) (lf 8658034745) (lf 8658034745))) (node (node (lf 53328528777241) (lf 1035935127148740636) (lf 53328528777241) (lf 53328528777241)) (node (lf 103915996946589) (lf 8486367051903113101342) (lf 103915996946589) (lf 103915996946589)) (node (lf 140202833862871) (lf 8781496930589865377800) (lf 140202833862871) (lf 140202833862871)) (node (lf 115457138711704186634747966) (lf 1153042459476590672) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 9740205152082650513412) (lf 3277089) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1941677) (lf 1144021520219095098) (lf 1941677) (lf 1941677)) (node (lf 1026932878649893058) (lf 1144046261780856928) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1621361843262521384) (lf 1071977666989375580) (lf 1621361843262521384) (lf 1621361843262521384))) (node (node (lf 116560313417874) (lf 3391829) (lf 116560313417874) (lf 116560313417874)) (node (lf 8855234388183685070992) (lf 864776900026302492) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14698586323) (lf 87966299349024) (lf 14698586323) (lf 14698586323)) (node (lf 140753663525040) (lf 87966299504672) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 103914654638235) (lf 107212988088350) (lf 103914654638235) (lf 103914654638235)) (node (lf 12819341499) (lf 9150341751067296202780) (lf 12819341499) (lf 12819341499)) (node (lf 6241869851) (lf 135805658841168) (lf 6241869851) (lf 6241869851)) (node (lf 16980598971) (lf 1062952873400860732) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454623) (lf 131954482855966) (lf 123708011454623) (lf 123708011454623)) (node (lf 8523341883) (lf 1117024660258488360) (lf 8523341883) (lf 8523341883)) (node (lf 70925010329681) (lf 1071931485487497224) (lf 70925010329681) (lf 70925010329681)) (lf 9408965512754617893054))) (node (node (node (lf 112710479126669) (lf 3473717) (lf 112710479126669) (lf 112710479126669)) (node (lf 1360121175547961382) (lf 131954818703432) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 44535120437257) (lf 74774777217032) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 7231916395095520575514) (lf 1941613) (lf 1941613))) (node (node (lf 7895918115861830975622) (lf 3375457) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16443220149) (lf 131953476108340) (lf 16443220149) (lf 16443220149)) (node (lf 14832804051) (lf 990890336124108848) (lf 14832804051) (lf 14832804051)) (node (lf 2007157) (lf 9445732852826087604256) (lf 2007157) (lf 2007157))) (node (node (lf 14832607389) (lf 136352529252472) (lf 14832607389) (lf 14832607389)) (node (lf 68723570860085) (lf 8486403079600620503068) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725987057693) (lf 1152998479548645384) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419804) (lf 1071964470836248644) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12148121769) (lf 1135014319756378152) (lf 12148121769) (lf 12148121769)) (node (lf 35738356162593) (lf 9371846805035894243374) (lf 35738356162593) (lf 35738356162593)) (node (lf 17248821469) (lf 1153006176398475290) (lf 17248821469) (lf 17248821469)) (lf 141304359002305))) (node (node (node (lf 113261375897734) (lf 3277117) (lf 113261375897734) (lf 113261375897734)) (node (lf 1958063) (lf 1035945575126450262) (lf 1958063) (lf 1958063)) (node (lf 1794255) (lf 103366106644540) (lf 1794255) (lf 1794255)) (node (lf 9298240007368016167116) (lf 84667764621338) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1319065) (lf 3482023) (lf 1319065) (lf 1319065)) (node (lf 1564823) (lf 131955757809750) (lf 1564823) (lf 1564823)) (node (lf 12618104422856248573974) (lf 1153024867290767420) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549845) (lf 999895880608301104) (lf 16980549845) (lf 16980549845))) (node (node (lf 14966595743) (lf 131954482806808) (lf 14966595743) (lf 14966595743)) (node (lf 95509714830349899516968988) (lf 8486529180390187106332) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 9298167940976811344028) (lf 8781370829800298774536) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224653501) (lf 129749620490310) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15503581351) (lf 878307492130979886) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744801) (lf 9298167921729048674362) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307497681093) (lf 999895883695505456) (lf 130307497681093) (lf 130307497681093)) (lf 9482770506747171700960)))) (node (node (node (node (lf 4764803079) (lf 3162395) (lf 4764803079) (lf 4764803079)) (node (lf 15704899756) (lf 1135014320561684532) (lf 15704899756) (lf 15704899756)) (node (lf 811075) (lf 1117024662405972040) (lf 811075) (lf 811075)) (node (lf 8121016421) (lf 120955675050054) (lf 8121016421) (lf 8121016421))) (node (node (lf 12147957907) (lf 3195211) (lf 12147957907) (lf 12147957907)) (node (lf 132503030849681) (lf 1117019164512288870) (lf 132503030849681) (lf 132503030849681)) (node (lf 16040845519) (lf 130851279921262) (lf 16040845519) (lf 16040845519)) (node (lf 9372026984762366017742) (lf 846764695573987360) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 981871590655615122) (lf 3539325) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12953526441) (lf 8264852999531353325596) (lf 12953526441) (lf 12953526441)) (node (lf 16711950537) (lf 129750358917190) (lf 16711950537) (lf 16711950537)) (node (lf 17249018041) (lf 8191237177614407335996) (lf 17249018041) (lf 17249018041))) (node (node (lf 10625756950164884652056) (lf 1144021518205829148) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 9298023808194401697964) (lf 8486457123895660675102) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 140202699579551) (lf 8117450172732132589576) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985967) (lf 1071986461069115472) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 92919001325703) (lf 3408175) (lf 92919001325703) (lf 92919001325703)) (node (lf 12685025453) (lf 1008913531800387648) (lf 12685025453) (lf 12685025453)) (node (lf 98531217821735768226848834) (lf 1144046262183510118) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 8255283307) (lf 1153043559793819742) (lf 8255283307) (lf 8255283307))) (node (node (lf 5838675991) (lf 3408215) (lf 5838675991) (lf 5838675991)) (node (lf 434227) (lf 131951865495580) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 1112511164489383968) (lf 1744981) (lf 1744981)) (node (lf 1007699) (lf 1071944679626948640) (lf 1007699) (lf 1007699))) (node (node (lf 14832345243) (lf 107214464483380) (lf 14832345243) (lf 14832345243)) (node (lf 138001394393243) (lf 1080958479038251036) (lf 138001394393243) (lf 138001394393243)) (node (lf 14832853203) (lf 1153057309192093790) (lf 14832853203) (lf 14832853203)) (node (lf 16846119099) (lf 8781641074365243818044) (lf 16846119099) (lf 16846119099))) (node (node (lf 123705863938193) (lf 878296496611885096) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953575611) (lf 9297969755648862617644) (lf 12953575611) (lf 12953575611)) (node (lf 53332555735073) (lf 8781650052977196253192) (lf 53332555735073) (lf 53332555735073)) (lf 70927023841345))) (node (node (node (lf 112160656195725) (lf 3408183) (lf 112160656195725) (lf 112160656195725)) (node (lf 11879702695) (lf 1144024264971190339) (lf 11879702695) (lf 11879702695)) (node (lf 13490487432) (lf 135798813491208) (lf 13490487432) (lf 13490487432)) (node (lf 1639378441399517284) (lf 8191147086930162090010) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1261025489527685128) (lf 3539301) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 417815) (lf 900825488254632000) (lf 417815) (lf 417815)) (node (lf 1810645) (lf 1153019922709741616) (lf 1810645) (lf 1810645)) (node (lf 8121131061) (lf 846773492338098224) (lf 8121131061) (lf 8121131061))) (node (node (lf 18144022454295) (lf 878288798956634136) (lf 18144022454295) (lf 18144022454295)) (node (lf 35738221977629) (lf 9371846795140289593372) (lf 35738221977629) (lf 35738221977629)) (node (lf 12839492374438441861148) (lf 693629114103578632) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 114852565098911132447113276) (lf 1062957271447371844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 12081004712) (lf 878307491996762156) (lf 12081004712) (lf 12081004712)) (node (lf 70922862567473) (lf 8265006135112823734324) (lf 70922862567473) (lf 70922862567473)) (node (lf 1153045214564941984) (lf 87970326036512) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358904033))) (node (node (node (lf 10805715081) (lf 3375425) (lf 10805715081) (lf 10805715081)) (node (lf 26941189365801) (lf 1144031966183538774) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925339) (lf 9395814451) (lf 1925339) (lf 1925339)) (node (lf 9298226494919463764140) (lf 1153006175592693786) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 101715631349897) (lf 3506547) (lf 101715631349897) (lf 101715631349897)) (node (lf 2023575) (lf 1117015862554853472) (lf 2023575) (lf 2023575)) (node (lf 15101255893) (lf 135802839941188) (lf 15101255893) (lf 15101255893)) (node (lf 16443416757) (lf 990888681219424304) (lf 16443416757) (lf 16443416757))) (node (node (lf 14966579355) (lf 878288799225069596) (lf 14966579355) (lf 14966579355)) (node (lf 139101174472891) (lf 1080990364875931676) (lf 139101174472891) (lf 139101174472891)) (node (lf 1826911) (lf 792708306576998408) (lf 1826911) (lf 1826911)) (node (lf 139104664395965) (lf 1062970465587003462) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 26940786663433) (lf 1026927929101942830) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115557105825) (lf 9371846814931498893376) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443613413) (lf 882808890453426236) (lf 16443613413) (lf 16443613413)) (lf 9482770504547611443392))))))
set_option maxRecDepth 524288 in
private def p36692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x174c2de8b00a213119487a866311ce245445591091d3e170c885c45b095d442623290f50cc6239c48a884707be4416103828ca1fb122c5e38055169e1e3487e8ebb025239e287fc46521ea198c4738915108e124488290ff2202352a883c0950f194406012807f00e143fe880802521fe01da882c46521ea198c47588f310ee239c48a8847092a125c248802f220238947008e2107be0a241298077002200b401590fb024e441470f812d21e2372a882c1270ba63214640853d0b521eb418081032207137c058510184fa023403a90ff84a60a241ef83e31d3d43d679683df1c4643d48768f7f0b7a23b287acf2d07be124471190f5092a3e143dc827d08223af42e188ed15c228fc5e38f7f00b243f629e90e6a1f70dcc87cc32b21ef194411250f59e5a0f7c24a8f850b5e23b42e58f7e91db3cb424a8f8511da049c0968e7b21e70254878c549023d23b6711849108c6157c46788cd11922354479891511da2134457883305120a34257825300ea01e403d8dab21d600c40d24ae99796015457450ef9e621e9479750e988ca3e148748f2aa1db122c03d9004a1d7119475e8e9f21d308a433150e78b523004872c6910d65438e47384650cc6388a870c4af21bf0a3486ed0a31161436e388870d0b594366238846d21af1c4438685a2a1ab11cc138821ea19b060c1e78076a197041410a805091c7238c21750c984de01ca863c177215942868508493218e16f47ac84871c4d431e24990cd2191428685090cb090e124c24b85af08e211b486685bf1bbe431c71250d382ee05fc72550d184c6087a867c0b1071a02d2866c483090e124c70f50cba142124c24b85af08e211b47ab87a50b5205dc75485bf21933d442458e0e904b23cc412482d8d561a8a060c10f022203044168166a18f05dc861c7a50b511d9e3b387730da94286249849521864282862c23f0569430e2438e20a18303dc85fc4e3217b025405850bb84de087a85cc663216f425446750b587ee101c18050b388de42c61648016a15f09d435150ad84ee01da855c1fd051942a640086990ff5429e13b8072a14b1c7c29550a391aa2132850c493092a3d4a84fc1ef00ed42760bb85a4a13712340325077890641da7eec4891fb942660b881750601425e2df84aea12b235447645ab890e01922d3c5ab08ee169a34bc47908fe1692348c6970d221202813c70d0796409a3d9c70d0f650e1e1c387370f09424e22e8438a1230c9c10b48a7914e11aa847c88b115542361e2840ca117240c40848f791ee2482844c91511cd421e1e287e108250cce1608109066542161608332a107248c49047218e160c9c390508185ee104a83fc1c1082141f60de841091172454445507b912a239283ccff9085d41de26d8434a0eb234448988a8910b2214443891ea0e703ec026507192162152433c92310cd214e0f98618900b201442982cca0df030c25884f4a0db1c342cb87b305ee13f281ad035059941ae3858720a0d3040402650218e164082833c4cf0da9419637a866b0f05418e07b80aea0c31c2c1939020a0ab0c7c1e282af08193fbe0558574917b23dc45e485ba0aa0782416c2e31fde20b2404c80910b50b3615f82cca0bf1c3439887aea0bb241c82dc91b116d416682480e2a0af1c3c81650558cd61e2247bc923120920f647b883ca0a719c43c450519106413e4858908a09b1bd43c3504b81ca4126403890ea08f1cc43c2490d907a23dc4865045a052241a821c4df016d410615586b6a07f2454419503d9012221281dc5e70c09408e81180e49033242c40c50398e161bbc81682e90e4140de38586f3063a1c8281ad02f01c140ce48d881691f32054070480b901623e43605031a0262052817d029102d40b62f38618a0572204814c91b10a5409e39e87b290bb202c42e82e2a04b03847e4c2e31f922052811c8191216220a810c6ed0e41407e3688300a03b1cc436a481b81ae0c02403c8071035406e163870d0e7a1b5280cc0fb00a1405e1d990158e560cc61608330a027248c45e50118e621ec2807c64b043d1e362a1811e8f131e34361878898871bdc3c54415875a0fac1718fc910fd104620a82e7082131066038c410f7e310a806c14b201713a42ba500982de401e04a811ea00b053c02f50038df61812800c325042d3ffe0a3805e880b10141fa830091c7224431988039006238a7fec24f091a01827fdcfe11fc63fe64748ff7920622327fac2f5081913de38484f69fe7122c0aa805e84b7096c1718ff190823fbe48588609fdb121c0304feb84820182421c8f710853fa60f9861a9fcf07dc2f386169fa7114c7e94fe584ca1a827f1c4190be200642174fe18be219827efc8f311993f7632584809fb719142404fd9847a19ea7ebc0f3015d3f5616c87869fa7007c01b4fd18642104a7e7c4f30d8222fc7e6c91b11f5225648988949f970b8c4288fc9924621727e3c5350b253ef61e887311f793f16489881e9f87154c371875a91b7237446d4fc187560b041a683309f7f12c42794fbd8e1a166c3ea87b2813b027400b4fbb87961cf41a34fb9894601da7dbc487086d3ed61d7819307d51a76386869d0c3b07dc30e4fb3987a188c5db4fb18c42307a5f0c309061e2f827d7c1f30c2d3eb627e80cb0a6130b6383870918592f561d583ad17a93eae181834b07c92c4e181830d1625) (ReplayFast.packedGroup 6 0x21da580c2291c4523b600c842c90970364057420391da057424a8497040605dc0b58f871e5643a473c88e51226207c710846708c601ec896810f025a3fcc7be432d84ee43da101c8ed02ba125c87f849508ca080c7958f2d1d3e05fc3318e6511ce23ac48a88f3106623341968d8d1c0201e442581270256017c2458f28865b119433188eb11e6233447389151156211c41984951e563804425812b1e521ae479885c307c60cb2425c4951e56212c79486b91e62170c1f181a09097118c2df855e8d7314f424581550b9a44a2101c203092a3aec87488eb11e623345808f7d07ba125c87f88e7122a21dc41988ed02ba388424586b9106f049c3cec23500c91ae60ce837701b20b2c0aa832f89be02e2101c8ed02ba125c87f846502fe39f489891131096434c1ee8203025239ec73f86630b86239c48a8833108e22ac196c1a3051a00c4257420387ba11941018e7b1cfe198c2e188eb034223cc41b420387ba119c23284630406198c47288e71226245440f8847021e0a2419582530ca208d4110420387ba125424b846708c63e3468f8d1b0b8606844198839122a23544108875109a24bc087810d06ee0a2414687cf065a0cbc04881e904061e7487a86b8a1a723b40bf9113092e43fc0ae8e7d08ce118c87590d32276239429e848b1226207c13b90f9021e172c8955131892e43fc476815d02fe39f489883dd228a452c0949146a29712442328e7b1abe198c012807911ce01cc48a82532293211c1445147892211948a386631b56009403c90a6a28f0f7424b846708c6239447388eb12262454479881f1066211c43b810f021a0674144828d06ee0cb404881e9060a09740718841903221028a2c8ed02ba125c87f84652286388c3319141a282372a8a1c1291b9545062338463227f44e44725131892e43fc476815d02fe39f42488d6d004a09dc03980791bbd212e425913b07ba125c87f84652262198c7bf91051602211c89ec915119144ee24b90ff11da05740bf8e7d08ce118c87590d31d72239409691399226207c89bc10f225b09dc87c484b91da05fc889849721fe057473e846708ca118c896866321d639ec1ee8129220a211c425891511e6208443a8837021a0ddc0ce808f059603640aa80aea26b1944351512d891614f42e6815d11ca239c4758913122a23cc419884710ee44b41ee8289051a07a4101912b033a0dcc1bb80db05820ecc42ac6b91216210412e46b990c2215417186b9059d44b640f853d02ba119c23190d304ee43e4087912b824e44a626f8574a227125c87f88ed02ba39f471184650cc623ac6ef8dcb11e60f74094910390ee43ee13b90fa9cfb125c233846508c63e2c75f912b1cfa198c1ee812911ca239c7128913122a207c419810d033a023c06c81552205348e2f6843a9603118c89648ed892e43fc5808495092211944768f2b1e623cb47978ce919ce43bc331910f11d63ca447988cd1a463a7c2ea85a90b4e151c8948e009a47125479584630b7e157c093812b21e63992476c49721fe2c0424a849111da44046918da91b5a315462c8daf222617543d285a90b4e151c6a5912980f601c403a90e3805a00ac13d90b52251348e4768497092a12448718d231f0e3884899c07b225f09dc03a50e3892e125487f8b0121c609f43c48e2700f61adc58750f59216249a691c497092a43fc58088ed21c612442ea90f500f601c403a802d005609dc69151298e22074c28881030ff60c04363878a9a47349469190b52243051c0e850f5892e124471287a50b52169c23d847108fe152438890f51c45446e1038036a1eb124423284630cc623a44758e1f1b96240c479812d111a23342b0855f097e129413b80770d4a00b48168fe30876383a871c49121da3894713910f1c4123b624b90ff16021254248846508c6438c88688ed21ea36ac88986632252369a476c49721fe125488d83dd11da44bc87448eda2364484232849721fe0f7447691310cc523b67bf85bf11d944c61ee912f91ce24544239104a25b16fc88448ed892e43fc4768f7ea257125c23284631f163e0433191298b7e04bc893c8eb1fbe157a890d11b07ba125c87f8b0121c61244232848b0a7a44847c78f8d0cc6239c48a88470512094c892c0770026448e3288480a243124429e90db07ba119488887a50f523e2c691866311ce24544238289051a094c0fe8077005a00ac18082d3223f08d40ef511b892e43fc580849509223b0475e90eb1d763afc3d288e911d6240c479888d119a446c88ec5d10b51446e24884951d76125c75f87a522223ae465a846308f611c423f85491c9604b42af8561094a12fc13b80770d4a00b48168fe308763aa288cc53d0b51438e13e84911bbe0f748718915108e0a24129911780ea01dc88ac0250119444e6d48dad1b5e443e29e87a5221d444629e910f8b9a16a287fc22721fe43f479750ff844e08a47c590fd84ee194410f50f59bbe44346b64b01a1fe119487a866311d623cc46688e7122a211c3dc827d09222c048868d8d07be0a24129807500f6104487e510d804a01e403850fd908e09f4248846307be0a24129807500ee01e400880131ada170c87e8da7221304bc2af50fd9ada170c24a8da90f7212442e590fc960343fc23290f50cc6239c48a88470f721254248910900f601d412990ed05121e241ef8f2b1e52)) (q (ReplayFast.packedGroup 6 0x1296101822908ca21343318ae111ce24544238493092212948878765030605fc6f083dd0512321c129834721ed02ce23384631b9a04a40868377033a023c16580d901652b8624d84931c5d129610184a519cd213657087430406213488ec4930932122c88e8f5d02aa42b288ec4930932126c7cd82290922119413b8f89223a36ca8a2c5ed0cc144762268ffaa1ff049c09485790a863a0a570c20315c21d0c24c849319ce38aa877c42109d210ea673c53d0ad52b8624c84931c56129624182290936124c248846708ca118c2308de11c5e3844887815d02fe3734094844b0be23f8447288e91226240c40f888d021a00142174203894a3cb41018f27092a3cac5708f290e9a3cc42e88ce6a1c7157473ed13d1155339e73e84a51e4e125c24a8f2b1e5a080c5708f290e9a43bc7988f2f21fe339c6748491223a01ec0bb90c300ea01c42d3854721c5447679484951e563a7c2df911d1e321084243914522b224544559097088e138c21a51598842119423188e7119219842ae85ed097e10ea8a2c12702563994892c17f21e5447623284551fc212bc86cc8e7122a22aa83cc253051110e6210843895c3129479384951e56125c79790ff04061d0c2488e7d21da172c74f848b0a7a09f42bc8f8f1e6210441f185c3178e01545704f8fa21e060c8ad4f8384ee194411291170d4605fc7dd4e7d894a380201dc4831cf900e601d8001007139fe7f085f120f139f6210857309ce13548ac48c19216230268ec4250ca6120241cc6550ca61b52252c203094a20e473e8d1789162c060aa879c909b122c29e9156907312941018491092e1254580884d107243643a1807b02ee01d4038802d0056345c3aa8d211a3a3e2c73f8f8c9a2f05dc68b8d191f023e0c73fd0b504f617543d287fb03a60ca4180484d9efa1d547c2483984062c0424b90ff094a124473f815d1f1e3af47bf8f8b07ba16fc0978277156e3e2441c8dab11aa21348824f8f892e124423287551f023ae41ee82771f12369c7c7820708b60a347fd88471ea2245421090dd91ce19842f684e308753e3e23284871ea2115c7fd4f89804a01e40394e7f84062c0486c849721fe1294248910d1cfe3e2475e8f7f1b560f747c7502d84ee44d27c7c20708b60a3486e90969f131d547c18da7092e3e043d28d190922119413b8077002600b42e885a90b4e11fc352902d08b63fec7a884370a0210ea73fc49121b2125c2388e7f1f16349c7c64e7f88e2125c24887551f023e0c693c7a522392c0625290ed094a12541018d2716023e12694c0791fe52c0624a874f1f12122c3a181550bae2c0241dc87d1075349e24b84a504061d0c892818302fe349c3a78f8b04ee4512693c53d091609f42488f8f22b610447608d271a5239fc1ee812902aa15ec4c584eb09ae45668ac8480a2b714f42e687a50ae6168c38884b50a0613743fd840b05ca0ba48ac8481084a186413b86a4a2b3193c32686d4a24b080c3a184a5092e45643a78f8b0a7a44928acc53d22b24496245849104ee44928acc4971f1f14f42458f8f0b9a455e0aa85789577006c01a44a58406129455d514188b6446a861c177218543663a787511efd39f67bb87551ee52aee71187551c3d2ade1ee81a0894b080c2528ab7157639f470e50ad89d215f273ec743092a3e143a78f890bb6052c580c4df0af92aee3a1853d0b9e052c2bc4ab7a2ae129455b8e1c957303dc0e64ab79c46080c3a7849708e212440bb8e2721863892252c4a522ad15be18b840a894b388c101874f094a1d0c29e8e270b9a15ae26f8572894b455c8568e1d1cfa388c10184710e8615ac55f8ddf04fa12441ee8ab708221fd43f085771576168c2528501157115ae2b590d90ade125c580849108ca377c1ee8e25225e05740c1817f0302450433085ed04ee01cc008802d22b202d406c819d10722354426828d03fa078a8acc2c505a60c02856d1571c3a388c24b827d1cfa02340128483215a38928abce1d092a3882819cf871ef212747ba4f87892e12547c348b7a06622da856cb01215a05740bf914108ca3f8470750ad892242b28aac53d221e411c2d451538a8e193c2405151891640128a7c0d90161430e2ea90c2a29b1b14366878aa2971cdc112500d890640328a3c4250da943a687486628067036401951459f16450e328913b846a087a89cc91511e61944423887705120dcc129913186560892875c13521d6017a895c84710eb245443a51218642102a889c5b30abd39e618f840c9a3f0b4c05a4371a16a074a101c2031e4e0dc473c82030922347c03d911302d639dc0968ff31ee5444e093807b21da01c47b98011025a017c73b90eb88e2047a68fc20321d60dc468f815d02ee05ac233846508c63ddc7ba8e770cc6127447291391ef1347e1018e7906e243b4875807b08ca118c7bb8d1f1ee6198c1e988eb11e623342af85af2241434e1e9828886e3080c793820321d6434c75b83dd025e049c2328f7722260dc47b950d3a1a60f741018e791a3f43ac68f43718cc602542a188eb024623cc195887706e20b2c82151139d6e04a473b50f98596447a87ac4bf0ac143ae1148f769a3f119468f90e991ce23ac48a88f3108e21dc144837304a60cac11a821ca1a7080c75b4e7d9cfa05fc8a18dde9cfb049c6ef90f3228539e61018e1c9a3f198c7bb4d1b91e6) (q (ReplayFast.packedGroup 6 0x80c408882f15c21a6c232881f109120be24984991c56124c5708491221e38b434d8465105e212633188e7227223aa417c4930e9e38c2408c4910066440410184931a9a080c24984991c56080c57084930d3620441ef83d3103e38b401982030926124423284630cc6239c47488eb122a240c47988e1111a23347148561097e38c42ea87a5218611ec2388547105e1e2c37a84531fc610ec708482f8ff61c4c10384531fc618dc6918e10903f124c40f87551c59207e2498e28902312642498e2b07be124c3cdc491221e38c2252c5cb225107fe10a80f90095030689f866280670304101803303fd0f56893866283ff126c2498f392286124c24d818d84ee3ce2060c203092600cc70140b391f61b02019c203093612642498465031a00cc7c88f9b1f323b143aa812f04520f740ff40338406124c019818d01660f540bf8e8509363e7c34d8ec707ba3e4c097912d0926126c7cf849104ee3e2406043d58926126c7cf869b1d8e0f747c9812f04fa0f542a484a508221e247d0875115d22d4a252c49309363e7c2488d2687ab124c24d8f9f225a3b1c1ee812f09263a14248910d018336d4103846708c60a344238849122a240c4108811022200147e940338166063410180c100650e1e09d8095016d0306060849302fe0e1c094812f1d010e1e060817f02ba08a42498465070e0f5433188e511ce23ac489891511e6207c419884710ee0f741bb83730936124c2488289051a06741298f89094a31746968d60894b0c141d981e9057e036c42a43d587ba08a423384630eaa3a04896810f103e244c422849105120a3412982071f1236c21c3c3dd0452126c249846708ca118c7ca8e870eaa198c47288e711d6244c48a88f3103e20cc43b88cd021a0ddc2b0808f059612fc05a80d90339030624980c1024e04a409790f31d0103061ee82290936124c232838703fe124c24d83870e9e1d547cb85d10922443424987551b621d3c0608f96870f0f7411484651f2a1d5487441ff8cc623ac479910281831e941ee82290926124423285a908f611c41038453051a3fec4238f5b122a4372019c229031a080c24d849308ce11942318ec31d921d5433188e511ce23ac489891511e6207c4078877119a00cc0ae817f1c9a04b489b40338406124c24d8ec9031a3b0c060803321f50306093812d21e63932019c2030926126c76483df1d961e941ea83db1976063476180b30932124423185610abe12fc2d785a908fe15242a380330b8e236446b890b12462424490879b171a2e1c3f1878b17161b5c38c4033892639341ea83db092244346b7801f09363b2465b8cbb0932119c231838706ea030408882cb03fe023c002803301690e1e19582770442015403a40b3840612642498e2b0406124c7168203092606346f0838707ba11942318229094a05740bf815b1c521d5433188e511ce23ac489891511e6207c4198877119a43d405944a58406124c24d8e2f04fa124413b911688c323744174387825e38a20c6c2030932124c2488465031a16bc252848b109a21cc7ce8f991d8a1d3c1ef82290cc6239c475891511e620cc423887708c205740d0812702523a0c2a1809509be048c032857b016e1be41c348738b960632426c5d7031912962498e2d0926126c2d78ce70b9a37841ee827d0922119411484a502ba05fc718874f0cc6239c48a8833156e04a46e644a58822445c25281270252441c6e644a584ee3e8c359874f16a215b4604418d84061294426848b0932124c232818d1f3a3e64762874f07be08a433188eb11e621dc4398127025243fc7418543012a15d403281230dee0e1a439c4990936124c87d8f9a88c30a2412980770022447c09381290f1a3a0a0c6c84d04fa104424d849308c23e7c76383dd031a1a6e11390fc831b124c24d8f9f0a7a122c248846708c606340ae817f1d0a04a434d8743225a0dcc0878fc510e51a6e2459156831b16a40c686990d36291424044618a7a2134245827d0822124c248846508c208a464483dd1a5e198c47388e9122a240c423888d1f1e05fc7c18127025215d47f984bf09d201e473888ed1ac13e0e1ee848b04fa12447c186b302aa2d4c4c5857509021bdc32787849f073e0c5724f8f84fa41e40c6c5a900ea01dc00990e721ca06327c1d159179134be245874322ad3226114853d109a124c24884651d961d3c1ef866311ca239c47488eb1226245448188f3103e211c4468877191205740bf8e4d092632ec245849108c20a3414482531a5a3e240938d6f0aea12fc2748eab11db11344764c89a21a44146b7484d99ce124c29e8de11c5a0f742498465045221340ae817f1c621d3c33188e511ce23ac489891511e6207c4238877051a0a246448dcd025234b60f4849b08ce118c1b9837705820c141d9810d01221ae2426c22907ba09f424d84930922119488b85a904a621343a7866311ce24548a4484d9f4634e434c8f82894b080c24d8499092609f424884a51a623e647cf910f030605fc716848b1f1e1d941a3832c8d730b8c7f8825c894b080c42684a509161194114866311d623cc43b88e7122a211c24c849309221ae46968d2f1d8a44743b8876522b6049c0948e830a8615d426b8d1d9a3a1b528adc3dd223f0ddc16583dd051a07f488f418d97322f240c6915980aa2d42252c203094a339e24c84931c55) (ReplayFast.packedGroup 6 0x10da8c8c6010875463e03981a700ed1ede1e5873d0f6d3eae24d8faaa31b02cc40b518b8bce185a8c4c46d08f219ea8c3c21f230b094c143518380e200ac180482589c610ea235c82508d546061038459006e439c216517f811e04428bec4a10b5145ee13190fea2d712148b544d189a2138436a51798a6e04428bbc5350ab945d62239068a2e722544445171912a110a8b7cffb0f0d45b61e38202822f045c111516b8c0210ec8b4c0ad03c9459e242915589c645528b2c6f70f0d09d63288467043e120413a85470405458e3d285a2a2c31cfc1a3515f8602034606680d1002d4576243879ca2b707f4143515991163f8a8abc44709c610d28aac45d08694546236805ea253380c03d912922714526463855ca28712fc21a513f8052012a89cc23500b944de117805ca267121c02f512f845e3fb2896c14700b944a60a38e02a24f04cc803511f8ba61692222c6a50b4e181c2768444a1e704cc879511d812a005a887c871125543ee33190c388d2157a856c133217941be0148016a05b17ec30186d4a01b084c8724fbf91ea1a327d6cfc50a6e3eb40864fb19f8a14dc0888fad801e218a7d5c60d088503d6079804a81d303a407a83009f0f020c1378e87894601d26e3c48321592e362748483201a437421d853f0a8217ec36a48e38832238a497c49f22a92126364884892371c447d6491989263a1a48ac4931b8d244e11590fa90e7128c439490b8946430a481c70920dd10b620c842c88571064215442f883210ba19ac2c1066913ce38484f292031c247df47198e061c6227ac70909e91e6638287988f2b1c143ca47978e0a1e5a222c41b0889044e02981128217014c085411180a60442087c053021d10fe20d843e8887106c22148ff8c3e3ec2086c05302190b3e15f82ce8883106c22048e787563eaa46ec13311cd221e4438b8c9147128c816488789263e1a438c88710e12076443881c90fb242c45148619216218243dc87d10f520a643e8828913f245444f48c391ba230a45cc8dd117120ae46e882a8167246c05948fd92362462434c91b10d1235646a892e90f3235443c489992062262431c91310c523c648988f091a3244c46846c192021b02452c8ff0d81228e47e86c088d7228c23548a1914211aa44fc89f08d52276452846a90c7227423542e390c60b8a430c86105c5217e42f82e29f9b106422c85f100323f32849c4212125214e3878852a0231c3480850558fc241527f3c70f1fcd3fa63878fe89fc711647f147af8e1a1eba589c30f16251ede38687b68f631c343d844bd884612f221ac42108691ed638687b48c331c3c30c461d8e1e187230ac70f0c293ebe3878fae8c2f1c3c30b461b8e1e186a2f5c4250bd510ee210843a89fb1c4427e50dd88424372673c4a319cd440e3f19060a1ff08dc8074c2d8e0630b27dbc4211f6d43ee041826302d601d423c821ea1eb08ac10f50f3860203d4874c2d3015d439e445880ea1cb08ac0f050dd8906139c301843aa01717648054c5d8a823172869c1fd0bda0782864c0f32177084c025500b8906402a857c46d08ee15d23c6c26703f50746041816b0f1a0744008809907e6100c037909d84ce0c0247ac8d511e941e624190eea0ef08ac131821d043e11e432a834700e940fe250853d0b9e4272819c4a321914016241842109b6117421a4ffb8e6e088a014c02700513fe60429150805300a41804ff18bda199a7e6c42f1f773fe4330481390fa204a7c7c48320093e0e09c878c9d0f113c2554dc788a212aa69bc6f50f0934be21090769a5b194485d4d278eaa157a691c2e30d823f3442f4ce7805a09e40394cbb864202ba65bc17b0601322609d80ae98bb14fc36a4b8da066126424d8f9a90cb0b8c4438864904324544104b8b846a43f25c3cb87025a04bc7264b879d8604a47404b53863e102a5a8c65304492ba6180802d04e201da570c1a5119340fc4644ab99bb6371c0958e049247081c01c49218846120221bc421086d242678e874d1e4923ee11288f3858e3eea476ca3f14961f0452348cd919a23cc44748e99c6604b46e848e782d6441a46cc7550cc52236139830090ef009402548738f4e42ba1a3c2c707920d1a427c84f025204bc6e7485584ee3ee2427cde3025a370a426c17f200d0f5623284630eaa0f52424c6cd0c9e1864352482f8b82157a101c2c7068d03061ee82888067080c24980c1092200cc24c8f3502ee126c79c91331c0520460a38ab88f3708d47f64467846a088a060c03304061264249879b0182119c0bb816b1d0643b40968f9088cf1244101849300661e6c03d90ed09360304038801121d644bc7ca812d1d0d0306019879b0406126c24c849308ce1194231881102ba05dc0b58f9b1f323a0c876869b1f221d54060481180661e6c03d82030936124c248807504ee124403d807100ea094c015802d21da11942318f9f1a6a34dc7ca82290eaa198c47388eb122a23cc42388cd0abe16bc139830121a6040c0e9479b8066080c24c84930f3605dc715479b840600cc5708499092620443cd8e2b024e38a409690f31b991e6e3cd8e2b1c5a12442e7853d221e16a4718869b092211943a7866311de20bc43e884e905f321c093869b0512094c03b8011023e3eec196481f85a6077a3cdc3df092238ac3cd8e291c6204b486185491b99204610184931c5a)))) (q (q (ReplayFast.packedGroup 6 0x493e2d884a6a49718349255245a48a0272926c01f248e3eaa925c6332493200c44d5077922641da922c447003e124c1158d2d248a110c923cf37122949163068e0aa48716f42534f878bae3e1a920c7430ae548fe43188e50cc548f634b85a307a21ec2909d213200d48ee041817703a5074609c81d09e6b14f479a5239827248de2a18574a46b11fc2ba5233a0a20f928b1c5cd22c548c60aa8064a45f133c26e91b4a45304ec8035163893e458a804c1332011486e250817700e1485e324864709ce135436a51f990c622a28cbc5bf095122867d5863b114145f640988b2a2531e942d34e7f9cfe110a7c3c7750ae53cde44c88ac9e6b12842d24f33916212aa793c537113d3c6e0bb8f869d4305dc8be4e7f8c463f4a733c4191cfd380e2439154909b077405c409d813a049c8948ea11c0621342458f3308e204ac7338edfa00e11cc11a91391b1f01ac10f484d9c0620dc04e41ff842a083c00b818d81260c0204ec09d1c0606348e28f36831b07fc78d8419013a380c32b8d8f1dbe00cc793846f08e211cc4269139046a119c0c6821f065601ac0349007002e399c047805308d60442426ce0309163ccc238809d0a6e14d4733884d1e693c9e04e92289b1f02747018ced80fa44da0ffce0322ba027670181ff1e6e123404e8d8f00f2465a04ece0303fe3cdc04e8f27027633b2869c7430cfd33b6701848d047a192c87f921708ce09cc33f8ceb8e6e080a10dc0d9016907fe70182351c0607fc6c78079004a3c9c030846f043507fe869809d9c063c6c11a8f27013a45ac79b409d9c063fb404e8f350932106c09d8e6722523a840b181551e6614dc0298ceb00d2087c10e863903fd33ae210821b9c060554799809d1e6a126420d813b1cce14dc02991291d42063400b88a7011e47e20ffc32b114e20a4087409d9c0608d46768ceb0436380c90d84a1221a06047c48079004a0184237809d03fe0c02916c2150095027601281ef013a21da050c017014207928e9c07d23a5096e1d9825aa3a708bc8e9421b9e4e48b410d8f36a42f380c246844d003e00642f6842f1126485c79cc813006d086e701848d04363c6c6c7844d003e006409d823d00c2192c701823d091a12848d090ff08ce3ce4035827311e6126c10185470e6e16b433f84ed0bda11048b9842ea45b086c78d90d31b1d482e0c08070a1a7380c11a8e0321a63b7c03e91d384c60184239821ea1a7195c7938033089a007c00c8e0302aa3ccc20c813b1cce14dc029818d113e218c4078889006e434c217418d8c7218ec0c6821e913b179c36a48238a8e482a10dce03090e10842508ceb19da138c21d821b1e6e17f42fb848123a646d22fbc5470a8a17da10dcd8f1c06121c27184350842086c41186571e4e007c22384a11c060554799813b1cce14dc029807d00aa3b7c019801700ce01a4916821f11e611fc2d685070b51209e84a889c90471e6c701427590ca244210dce03090e138c21a92171e4e007c223842109420554799813b1cce14dc008808f0436057408688271046428c44c8fab1e7248bc02a8274a45f380c7f68073044e094c13782871dbd086e00886571e4e380c24384210942399c029807100ee01f402a8edf006609cc916821b0406151c240522d88360cb41118f390c723eac450c899114148ae00c842d006a12fc8a752298f3a380a8f4c80b23d1489e31c92258656119a252c53d02aa1292911c387244307742d551438aba111c8a152098276482290fc4e3196d487688683cd1f11486e25081832219486623e8466919b10b44669176a42f380c1038edf1fd701f47f552158e7a0f2c3d852138792048a908c4a102fe4432907c087241b0924030464f868a1d022fbc5f70bfa1b52268c5e90c9e1342406c80d112a3eaa905c655090148262439207845e0192902c5cb0ae5480e0c19116a403025409f91caa3ff18ec33051fd81b201428e6c1052399452629b91e50b6a3f148a44fdd8a7a3f728fdc49d10c54276038909d00e547e641491e4a3ef10a452051f5938a18b452c51f382ba223403b51f184f209ec18050bb89ae46d2040c0fb004a020485d51ef8656042a446c271111947b60c08183060142761e6909c887310e402881db017145de2da9176a3d704fc04a8122a3d3245c3ac4d1f81b2347a8f3c095022a02c2438c8710d8147960b1853b0219478e2eb857281fb03f468f51e188ea005a8efc02b005a0c028eec4710a9a152c65bd02d087505f60be8cb6a3b722e445251d9a36a12028ebc4b109e6132482d88bea3ab41e42fd90dd18ba120c21084df0942172c24085730e6640b48e9c0972391474607e80ed0601473e09f90bca39b03ac18051cb89be03ec05851c989f212f2275c4890ef613ac2bd51c780f63ffa8e2c48d047a01928e1c0af0dfe02c28e0c177094244028dfc07f0946339c84c9100a37b01fc8ddc0252373128c85351b78936183421f51b58c92191c36a51b38c562cda8d8c89f11a546be2108485090146b62a68345024546ae118867aa32712148c951a9846e07828d3c64b0462087a8d2c10303a9468e01b81fd03c119a624285f70bfa10cc62e857b0cd212028d0c27721fd24863bd87698ed2317449086d4a33f05ac893519d890a1804412519b846e19ea8ccc60120f1465e11e8060a32b0574251910ca2d708dc8b551938c02) (ReplayFast.packedGroup 6 0x2cf445588b3227a20ec2af93690ea2058c7b885d11ed54d061258060a2ff051c425c84b1d6201ec89c511188fa1a92425c84b00b22c069a685d70d6d212e9a68eed00b216bc7b38b3d115622cc89e8821107608d458093491e424d0416a812b2642067c047884a9603019423885af02ba4dbc5808f21200e0b5473a85370abe15743a184bf074a02dc5a2c32b22fd2c060ae85af200e39d429b81630abe3dac3a885d11ee101669a68eed26c601ec7af8eb100b22d140ae8b011ece16fc59e88b310764d249b48f211fa7092c0324b0180b22c025a2c05926c62d147b3923100f63ac47af805504964d4c7e985b90b863dac7b884a10a7a44443e98578a6a73c84758812926b93f4e758934d1dda3c841ee8b1f169e4bd43f585790a7a150c7b581631ce92d1611a936300f63ac459e88b310763d7c2df8059269a3bb40329369168a3dac0b18fd2968b2cf402c80651ebe3d5445488950926114494b84ed02a604ec34b85a711e6119a59ecb451ebd01669b1807b1d623d7c236847108e6122c02b80591ece16fc59e936f163e3ac49a68eed200e39d40b18f6b0b5244ec34c92750d661f845a783dd26a54dbe09590071ce92cf69b1807b1d623d7c2458f670b7e016402b934d1dda05740358b3d168b24547aa4b3d915622cc89e883b26923c849a0812b167a2d1414081a0a68339d49a0853505aa02541c380af097e03642ad81a326db1d0c1e983a6a6c74d34977847326c644ea8bec01f08a245f448a44a5891612929b5c15d26414da60938ab702a63c829b3d34d0d614d9632886a4a6c709dc3584341868208729b0c0d90349490e3a8924326bf39f42af535da20e39d29adc47d002d4d6607d8876a6af47e425353558ace02da9a9cf2105aa0e9a9a8c49b262d4d3e2f38614a69b474c70b517da2fa00da7e9c13b1ce9203600f8453101a3f4a9a5c239029a01729a4c12f156d4d1e16a81dea68b089c10f53438466087a9a0ce751ed64cfe09e9124a67b052420083a6a677083c0ef40eb812603ac05a5339849a192c94c53378bfe17e436a533580ee06d403953338b624cc624a84aca14312ac85084aea65f0c24167486585820ed4432532d803222ac45488ad111622548458e7f085d4cae24b84aca65308dc111532788aa4acc96d5325891a0944031532387ba0a32990c5370256043298fc12f0b6a349e29a8d26a63b4364330531b8032115c21653199f1248749545317803e110a98ac07103a600ac01690b49f973f2c93c43f987f2084415e4f878a7a13362448f86898f133435e84c6a6270c1c070531181862402073c5530dc6133206fc0e705ba037a987c7250f294c361848718a617121c21a5237828648da984c2fb042d4c1e11a81e49cf30ab473c53059236149a981c4b1099122be45784a8a60322ac25752ff8536087a97ec5e11a454bee8be80389583030c8eb4abd8642103a55acac1157a18b455a52f988ae12a297bd045059d4bd61538410a5e7120c21d52f188aa12aa977c23500c14bb63c0877f0c0949760ab80b8a0871b7438c4bcb8ace1bdc3c14bc58b360f443da4bc18e060c5405e8860977f090c92e4bbb858a0b248214bb997722f2c5df834b17892ee65dc8bc106ae2eea5dcc35106c22ee2975cf1904523b9a974c58723ad4b9e47986a2819323cc35240c58192031400b52e588ae006401a52e384720272970c2c5059202da96fc2370c094b7645584aaa5b717c422a842ea5b31a9c92e52d78e224b56385852aa5a7439c7e952d1879a0f2487b52cf89ba3172966c0cd002d4b2e40486c0a593161448052c7a106235a962d2c1258636742258da4a58711642298f4ea5831154227845b1b354ace84784aaa5634acc95852bf9012247a95ec62716fd4aee24984aaa5731c3c386869ea30300648c052b7851200cc799d0a31e65498622b9260a56b137c2bb418d817202c4162818ca5674acc5db862f18754ace318862b17654ac65d78c170c5a307a06ac0d5019e005a957c63b092e218a416c7a510594ab60a48401039d15f629a8495113d15de2bb84710af94aae1a083450f614aa6026804f03de4732953c3ff05714a962a4816f0b494a8e11e92a18c96088a94fc5dd0802075294ec449232d4a6e23992998676088a94bc01f088145468a88f88a52b025419d8122a41f1234907529389463e22948c2cf205e038a340d03703bd19e633c84730d014a3e34a861c902f02fc18380e1102a205c809902909e61af4166528d817a064407247358e661cd4240528b87761e5a13dc27b02ea01d2944c44909514a1e210848309014a1632890f48fab1cc43ea8782a5071cbc8425281877e080a93fc6e30ab21d6a93ec1c1071a103a93dc7250f2d49e6371830d24ef0d8416652758fa60f3c34c9010a4e71b74824c0e120921c62938c73704060f1c87f526f8f7e49b61d883e6a4d71a4c3da5269875e0f9a919c6dd0f8648cc38c5075817a03821a3c115068d163e24a84a720ea163a933c3af24cb1f24187871924c741441f352619fc63f347fb846524bf22b4255525d8c8a19f2889c5352225496e29e849f090149169228d7908be08ac9298d46a48b117c9228edd24aa380292cc0f72179495e24b84aaa48b111c04e924524ae37b2450c41b1141495e9268b8b1dc5491622f924524ab08bc929c07d1fd9494611781550b55)) (q (ReplayFast.packedGroup 6 0x3b406b4ed78b6216f476b539b88da4e6a9eec497094d4f6e24993d9803e4cb28cad19524114f5e29d8862a7ab4f246b0410f8a76058c08753d3858a0b1c1d253d185920b1c0914fa58b72170c7d253cf889212aa9e6c44925754f2e0b5910108ee467a9e4c095027a0b5405b516d844645b410f527183ca49c433f53c785a622329e2c17f1c194cc62dc9330a78711ec00b53c1892e212a847d08f095d39d60a4816b1ce94efe238847f0cfd4ef64559332a7770b540f253b9894205dc03a53b7894201da9dac0950249478618091830056024c8f05183a132460a9d9c71101a60c020e5c14901d2072a9d8c31726dd4eb63068791187d4eae3c88b10910b1efc4425291860e4a42919c30f2465045e23f81169f63014c7d84fad80a63eb29c5c6eb2715408e0c79022a7071f249c1529d89264a72939c31524e541d61839074a4cf1b64933524d88b64932911d22327514526095914882f317540bc52c388b64b0a83bc08320ed49f618b927c99e708ec6794923891a248a9c9c3c327254e061849380a1d701ec875537b87624dea9b8c3b726e14cbe36f932ea53308cc94c515180f24542938c38324e14a0e1db928284f7128c13d51c98a8a47227ddcfbb085d433625090cca463122c91853298c964ca29d4c48708754e9632985eaa73711e433e5369a32a12aa959c48926d148462258faaa32b423c217510788aa10bc834d08f24ad3d3622a92569e972cf419d822d08fe088a0b6c13302da04741df81ce9e8f1bf43024f41a56610b279dc2d501710b0e16182c122f139d604a8e749e6314f4792c5cf0ae93a9e2de84ac9cdb1d0c3334e0d827e441a6ccc49308a24c5a67cc53d240933de2a181450af533d6116833704c20872679c64b066e0882491c25100c11966012807f20d1118e3068b0483ff383479d93a51e8e07fc7f98f4083ff484445581ff1152222c410913d1e96118c6cc85bf1e4a248c7368537025615742af86e3112a3d2c223805308c636646798cf70832130432c842f1e6200040028fab264246547a641ff9e8e118c6cc8cf919ea3a9c07991c708da11bc0128877243a07fa908cf4b088e12aa7a5cf4708c6366401290729e8f118c03c8d989e4b1174792492388c6366403c921121d63d1c75389231f1204ec02f848b091a02742ef85b923a609dc3598afc9247118c6cc807921d6484423684a300be018404e81432752177c8e98afd047a1aca231ce0d08c63a9c4918f4b157712348e349239c1a118c49193ad1e81248e2318ea71c1a01ec9cd8cf919ea248c25f91c7028e03dc23681cd03aa02e4058817102ea0c5c008909d0819248e2318ea71c1a01ec9cd89231e4a027422b80192636224c7fb8813115a4eac91b8f4702ee486c55d81cca757118c75381471c194e6e2d789231e4a027422b80191e62124c25488ab111617c4217510fa21e164a927c09f002d48de24a924e88c7118c7065209892a4e6a8f4c5350abd451e2119146a2bb188c98b4f39840e3ce47f144639e76118c68b8f4088c716fc2318127025639b48ae8495246d4576231812712463c9497c88ab11163f8c8e28f4a88c7248c7928457003212bc45588a9227a222c21785ed08c6457232cc55f10c619642f1872723d145764918f2508323f8c7a5848d049e471409d8e6d00a614dc43190d38abe18e4869446392463c9422b8019085e17b423184970abe3d343a18fe31e96123432290bf849e19fa772c07d2065248e04e845b1c1a248c77293ab22ba48247364923a756457473690bf013a12ac456908b12454ebe09d9124a17f383406c813b217d4eae04e93a589263cc28aed3af1e8214dc9d588ad211622a402993a5233a3d2c04e8e0d00fa3b948ae805521fa3d349578207000e003401b515da2ba38329d7ce0d090e1e740aa8e0ca75b43b475353ab895602729d4c143026a3d042df8ea6a63b4c7448a53a788b62bba9d2c79b1c194e8e2f691fea743106c29a849910c54e7e2cd87b2a73b114c45050098a924022457c55d092a3f7c4575237a24a3d1a8c8c4852321458624592368237046c8b0539b8b7212a29ccc4db26153ce679c8892a3f714d48fd5397889e3eaa9cac4531f554e4e0d78abca21f0edc3978331221e1e5a693c5b1255e231c693411d812a04729c8c4fb0b494a161329284910b1c94442926ea71f1cac3ad4ab98dd20b32427c84f15714e362c39310a71715549815389862a410a811c0bd061a408c9345387817e03829c2c6e505994e0e18786d906a21cac1f38885910a1d629c0c6df05994c3636f930ca6ff1cac842537d879e1ed29bdc7bf26f31c943cc537791fa241a932c6d924c94dd699b867aa6e71de42bc53718e5e1e625dfc6a9177d4dbe1e1840ea6d31e0433e53679296005a846c3230fba4232875c16b026a43ac02f801108da01c2954c3cd25514d8e26f8528a6bb1e3c27685a282f31ea40bc85a8a6a71bbc39052938722104202cd36700b24a4c6d0534d80fe46fc07f821510ed4a561ef87510f9d4a4e70b917f84ee4a4a168c2d1042a077a02cc0591c2d1dfe3bf86d49ee30c04446833704393dae0b581371ceb0cec08e4b3d827a4a5255dc0d915752c060ac848b1fa5212e2df84ac80b3212c02c8e74909704ec4254059909601640a98f21167a2c047b34b3da2fe3ac49a68eed1096049c02c85af0a6e) (q (ReplayFast.packedGroup 6 0x18140f1417b804a2152059c2df263205ec72092571152225445888f5214622ac44588751042388c2498c93192e1ac43069211236e00040058021004610bc21685ef0be612c4059825304e21a34347861b0c86229446192c9034502ce7118e410c1a1ac46fc8de71926325c0c0911708f2128410f82251c76089c11987b70b7238241ee932303460a24102861b04aa217c17482f50166102c3c98c0a830317b47118e410c1a379c01281811c7616e40d1861b0c2a0bec2128b51002e046417a81848347306c5828c31008e147c5da862d1f6506060ae8c93192e32540c0818302fe06746e981e103c6089c11982cb1c120f74991812905120ddc102810d04aa1ca4691417b84ee00947dc815d09461a0c16f8df91bce388c2498c93192e00bc98c8919115622a4459888b112a234441d817b08d218e41b78e3b0b7216442c984ef09e21e3c39686a30d4a1adc30387b90886000421785ef0be621f44528927100e1e5c16d83d701c6068a1b7cdf91c4624640128fb902ba32540178181030605fc6e9819d21fa154487b82271c120cac048419d842a083c180417b85be388c48c88a9004a3ee42498c95083205ec10a820f02fa374c9eb91ed1c7505ee16f8df91bce388c48c80251f7205742518073192a00bc87e855121ee089c704832b0122374c0bf817b012a04541a28e3b27fa16e48a391fd008a470a048c3dd116620ec4558875104204a40858373033a0dbc04886e525214fe609e81228923031c18040c18452030216fc2df1be2124c98c93f904a609dc2488dfaa7f317c401293f91bf6128c7dc90fd0ca224648b890f7044e08cc45586071bda422444586a10d4a199c21586b70fa61e7c3aa84bf0fbe0d1c2bb8df4a7f318348b8c49312324c9c454800122e142f600b809311190b7e16f8ddf092642f412982771bd2124631d860d0d1a23d424850bd892642f49e751e780e611d423c84a1002e089403791d7819a4fe285ec5f109264c6445588a91116225496d842b000212fc7d58441088637a4276860701f6128c32886a10d4a1adc3ec87df0a55124645893ce85bf4c642f882df04a612442498919264e22ac45888a90002222c85188951f5610ac25f8277193a42f41138229103e382c44682d501d542f6143828903fa0f7431fce0b0aa308cc9a344918be21064640827704e209cc71291cd0c76495c88388ab1152000c844888b255e47fc32f842b0aa208a425f8e1f2866380216fc5f1004a4c6416f91171f72124423a8479094212ac99388ab115222cc0009089112a20ec31f8fab1c7a087c2dc8017046602547058dd5156f058ca18463f9c4a4d148ff42df8be24c6455b85af0b7216fc85e849312324c9c45588a90002422444588951f5610ac2208443097e182c16f82270452087c87e847308fe382c71b81570ae90b7e25887090be23f84333863f0dc6475c98182df23b542f60ae8427190238840bf8dcb217a089c114943b1c0142f685e88ab0956495c0198e25226308cc87e50bda11220844458fe125b611a431c80052262044a55bc5f12632106425788ab115222cc84488211116225441d92db085600040018005097e2adc2498fab0882110c27687090962181c30590bd1fc2197c44f82270dc61ca42a89303116a202c87e8c9aa17b05742348639044a0cac08990bd1baa03ec8f350bd89461a9435086b70fbe1f6407d852a956f05742138c8101f62adc7f08227045243f440f821d1c020f2416a833b01d64fec0c24ab788d218e410f822504660cac7008113156e372c09390bca87743f416893faa3fb22cc41d88b121460f7499181a303fa47f2706c17d1c194116822930ca87312fc21554378b3e1fea40fc215103d480e1199202a86b08cc9dd520385aa0b4499d9202a7f700940c181810602223410781fb27f60782a19c2d524b950c60948ab6a85f0f3c1e087faa6334c64a16c45508963452a15c8f31145236611488d8a85314d42da855aa7eb11549fa52cf8a6e4b3a98cd319284f11542258d12a47f16b428585a891df18ec91f487b86ee198c43d88eea84b211c333542384960b540a983a4a843027411490b8a83f122c0a1879ca59f04ac2ae5149817202bc25f808f2291419e96785d70eca1dc48339160a83b0f8c2dd81a0a7434e84463931ea837014c29b884b28334abc454541784964d1aa0ac84b1f5a22a2a09c5430af5504619d82330439503e0b1853b0b21211e423828ca1734c7c3aa90b8a53708e40a0929b00c9503604e931f11924d22423d089108d502e434885ea81321943605407812a04ec0585405812a04f405754038286150c09052cf8916050c2eb92cea4070c044469202a7af014c9eb5319a63211b422a93f527ee4bbe03c92eea803181437e81dea7ff0cec0c253fd802e09dc87b911702324b440c253fb8bce462c30286fd26754fe61e4811903094c66223845527ea4c649fbc44b08b236929fac44b1c394c66012807926314fce09785b5263e232455b53f188b235329f7d2cf0ee23172967c579259e15da8f5c54323d54fb601290b0a7d70b140f251a38036468a9dad3b502b5482e015920aa7d3117c4a253e788e211fc33e509d805a42729f2c497092636b269fc5b10b7a34fa43bc0f310ed19e612387810cf146ae32591aaa7c7125c2498ebea7c3166c2cf852aa7bf00ac0c084fb0126) (ReplayFast.packedGroup 6 0x10bc2f691250b7e1a1c8dd8d9719d1449600c88ab111610bc2f68d971a313efe7df8d20a0d345748be4f7181263dc27f0c5cd0ae9359613c8d651716345c874891524ae425c7c04fa98f3a22347a4c473227536fe11493229b2f43ec8be4d6584f22e2c6cb8d6524ae425c7d34d659b7e0064455888b085e17b498d84bf116620ec456908b1162428c7f08d651e920f7411a8dc1234607f41458253227611f423980a100c93d269268f2c9acb3d247d48fa707ba16e455b812f1aca3a2a7f0cdbf003222ac445842f0bda22cc41d88ad2116128411a8dc123464fac0f281fd063245f47bf8f2d0b7e4d249ef91f29b7f0064455888b1b7b10bc2f691ba9b7704ac8f24d9784f2365c92b89151f15365e13c88ab11164c6c25f88ad211622c485182070d6200e406c82072462055405c822703ae44140ca8b349acb04ec04a914f03492b9e26f85d727de15d213cc2791aea345c6b88b8b1aee41a492b863b083222ac454887d1ab204ec8928d730afa000c96d487d80a621f23e7c3e30f221f3a1ebc4b123b64c0a13cc3d7171609e49049257212e36fc2528dba84f34f9468b88b1214622ac99380031aca2b9c31d8dbd04f2365a573d0890832227c29992030afa14dc7f082291b262b9c6ae52039b22480c1149144a52308a43aa915b8c76198a6b2c8ab1162345c851913d22b64a44234863b0cb636ec2df929b0abe04ac6b25291a112054c7e9847305aa092ca1a8551227617b40fe82530cbe4db4145515ba52236f4129915b0aa14a4684486610bda50d2901d2031b2148162f68dc0a40708a499190fb83fa370611a81e09b7b18e489d4c658a7a1d0c9024c638e86508a343c2290eaa04bc87d4613891605542bd43d788322e2c6e0849724ae22ac90180010006001411a92311b7236f46d5864308d208d49188db90b7e495c459883b1152225445890a31156222c410913d092e319463184410886184c34383d71b2a0f749a4812f0516030c2ae81a5098612c4188918d01c50f5ea1a83d70bda10aa901d2571162428c455888b092e106421785ed237636541ee823503c207f41458253227648c431c84731b721e746de813b00a6358a8ddc24b277536f644f857d0a6614dc6de8d6315cf05fc91443d7896212fc6328c6316020f5c9e48db90186358c26181631f9d0f5e5808db926424f246b1409181664c64046809105da0be43858c4d18e231d46428019122a45f445581fd111610bc2f681e305aa31e420583dd0c5a2b9a048c091016635141eb90db9be200642499326914b00649934091a63222941eb809121b6006424b9326a22f12c469150e9a2b222aa86dce251f7f124c68fc01f05bd229604883d701664c646aa84970c76495c45888f5114a094c346860d1a9522966aa9257115222540468d4b23ce006c90840918166023498c80911a8609dc25180731bbe006c48a84932659024613b80b3011a339c251931900e6445c008801b005643f496890f7044e08cc1638033060212ac45588ad1116422c048931b25ca12fc68f40919162428c455888b065605746a39323012207f41698d4103c604542f69439016d0f5e0598d5307ae39049268e2287af128c6fc80b31aa6023498c827721fa01cc119801b1c4600cc16fd32d1229086e047821a816702cc16f83d719150b7e05982df07af1b2403c8235227201842368473221a119c0a9834685bf02cc20c8c99190a124c9e788a905be328431d83d719224f5c63488a5253211fc59e48a5892631d49e788ab211231e41148fe087af3264650863b190a124c25083d721b614cc2a4886300a631a21ebc4a1194232142498c9918e21c34388817f18d2014ca0d92af191e14cc2e585a285bf128c386870f030309dc9b240b3816606041eb8df283030f5c0c0427984a6030207cc0f921d1060616f80b32632387445281811c5646ec9484181914a02cc70e8c8705be009498c84270942482c0398071079a06740c082791f7d22960598e1d05be4c644528e2b24064a4671780fb24b9238e30688e2a4bb126430688e30002000c45085350a7638a46e684df239d480e07d84a31c56378401282771f7205749018e290b6a43f4119940ca407137ca1991cf21ee4b4410188f3030a0bec42448a58166387416f9319114a3efe7df8e2ea3fb0e5c0f14fbf8936128464385f10c1a238c0009211112e4f7c9019089013a08a48ff48e38be218ec2178fbb11c6224413f8fbe914b12840598c871bc20b7c012842701f622942478e2904ee3ee49ef818302fe06746e6812b0aa243dc04e815b0236080c3aa91230e6e267264bcfc5264122960598c87004a4f7c13b8fb9030606740bf80252032137ca1985cb0a7a12840358183114a102c87b88f30406228c2d187370d6e14343fd48a585d20b4c92e81e320ae0cb432880c885bf02cc7168f7700f245fc7cf86b10c1a0b7c9ac487d8a6e4aba059c3d70165217e1e1839108150f5e1eb887d004a01e408280f104e6217a1ebc02500f2012c10a820f10fa09cc1eb823500c211b423792cd221921f67c484792275217e13883d7860208d41eb40998132005a3cbc2c503c51e4e12582548e5b0b2416280b48be716fc78445918c0a1e2c2f88755152d0f5e859806086df17c433342df9fd22c1212ac15300b908163138b048347208499041818096473416286c70da6))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc69f85f10c0a30ba13cc37d0722088a0d1c70b0a5d05c601a85d9020247040a591cb09be2eec0498097016613f496a40cf806a470471d8495192a326403f80250202033c0258e35041e085471185b1213246fc253806f1c823fa435888b11152094c30688f5112a2e94088c68f0b1a10fa067d1c11c76325464c807f004a1764080804b041e08547119099237e440403781d31c823fa43588475078218340ce8ba51862161c00b80cf185502ce03f80250bb204040e6804b012305d40b8819c806b4c64059809104f204447818cd319a23a44471801903463c0468b8eff006a396c04a813b2536027409788cd097e0dda01ac41900a604ac01a809d263e231c7e2810f06562e2c2338f050c7247ea01ac1630b6a00640a98dbd05aa452444980d9102600d20d1c11111c6129477f8f0303463c0c9d78e5b0a6e014c00c841917163c1477991bb003e22246b2411191c60fc40888ec51d8e006468b8ec3106602741148b8b1d9218ec7334833803210646de9069111200245c58ec90c7647ea1fec3df1d950dde1c380b105a603b47d4411191c60fc441a8111013a0f7411480191a2e0ff44198ae1263e04bc3aa88cf119621e47fb8377085e0b2c2f6930695c33a0443dc13b0f3a11c476f48458b6a4c7c0978ae0906702741ee8229003210640b193f317163e5431d849d1f764f5c2f68845215637021fec22900323e445c582351f3618ec43d8fbb0bda0792088c01902a636f48348fd31112223c449801b001611cc7e28fdf10260444419929b214e12fc0a98fd3216611b412582d5160232bc74094290e861d34a1183a71d120efc1fe8c9701b202bca0b809323ae427c1804c979e2600e2419c1630a764894089411196023e4494d8e83025604420d1d159101d00d60958035033e002c0d18832906b3e6400c8d171f2616d464b809d07ba04bc46684bf1a323a1404a813b016203640d28833106a222c845922b003e3dda68cc019156e20cc41a88211116422c8f2842f0016346264bc019253636f48348e851112002c0b18c9687e339dc47183f1094a3b0c9d78e4d0a6e014c20c8eb7003e41a404e803304521d544778b8b1d9141a600c8dbd21ce41a401b41118a6e044273bd1c907e2238c25293af1d02006473b801f21f622444498879102600dc0fe9417013a08a41ee8755025e43e687c8376a1f739dc00c8dbd085e02742f6822907ba1d5409790fb101e21d41bb82cb260d43ee00f801921f5472647183f12392476c4488889112621e44098fc50a6e04ac02980190832044404e803304520f743aa8863244e0dca088c1530aa23f4c0fe8473006e119c005832b0221476e00c8dbd013a1d541ee8229085e17b429b812b00a6106401988ef171608d46e08f7903ca07f400f82cb006e0ddc43a880ea393238c1f884a500323f8c4488893212a204c7b9801f006e07f4a0b809d04522e2c6e093a31f2946ee31d849b10c5446e31d849b113d43ee87d803687e3238c76384a51f264ebc742853700a64f7c6998d310032106488d8889111e224c7e28fdf10260fc411a8f770066007c43180370c7207f410f93c703bd3f3e26184c11f9d0fc629b812b1a6634c4125815305aa429c7e984bf08de15842ae87430b82508c1d38fa106560ff41f881110602023c8aec02d002d446e9ef8d5b1a6634c421785ed046a079416982d9111a20e489d50a785aa054c05c80d9007241a60fe94169f7f1fd420848e39afe35bc6da8fbf1112238c5c58db70c76446c001841920d2218c6d98535214d238e8ae8db51afe2e2c6db88e31b493efe6bf8fbf22bb2e2c6db911b893636927dfcdb51ade3efc20c8003000a41a46d98b8b046a36dc918863b1b6221ec29a85b523f6079445388e5118e17b441486870856197c04e84bf0ab247949ea5069800a000c20c84a5275e36c46b0853702562e2c11a8db70c76218c453887b11ca20a40f281110bda0cac8ff865f04521d0ca11809c9f7f36d46b7842f0bda2e2c6db863b1f7e36cc83490a79a2e36c2834d1bb28413efe6da8419275e358425280531b6214dc8dd809d1b0708a43aa88ee84f3024413c8e2f1b06126c70e4f1383fa15426cbcae51622361e1e287b49b07024498c8e2d1be609e471780b31a9a00644718e1c90f70b2c16a809d04520f743aa812f10f5356e269915c99d3137ca1940c98466032487b4279816602340488df31a9a006498c8ce91126204c88d84a304f133a605980911a9a3f8c71642798036429a048c0b32632024413c8ce91716360c24b8d5b1d32361c78585bf22b24c026c3c497092a12947874d8399d209e45c588a51ab710646b38d87092e18ec6cb8d83241222a49eb8d5b241222ac89e941f1b024c7c94d8d789b2f365c2528d809b2f125c20c85bf094e22a443e93af1ab533a613c8b8b19d136160b1853b0b2533a66c28f13249a3be213ccfbf19d209e46cb891524ae2e2c75f4d97803222ac844888b085e17b468b8b8b20d218ec6cb8eb92376236474f4d978032365a834d3e320d1365e21785ed1b2d41a600c88ab111610bc454889520d23afa8aec09723913efe6748fbf04f144960aa85749fc314f47f04fbf9d7a3efc92b8b8b1db13efe00f8019115622b4445908b1acb10bc68cc0370bda43ea674c2791aca3efc68b8ce9122a425c68c4ce9803222ac89e90891116) (ReplayFast.packedGroup 6 0x9840408d4ca4bf3fa49a781e084c3474c130525d8c764c72130d24d04c145ce39b8786a25344a444d4261a2e6098470844d9812e02da130c42104c6321c645822b21ea0874239847f0caa2094195902d2476136404b84bd112e10d400b8821005a00ac6ad80fd0a1e0c0471580b104c2049c0878dcca2e7474c926917b22e638b212ac07d04a911ae29d846b021d3ea68ff90951f5136f62df87551b7a129a92cc5a909fe16b291ec4790b9613e491e52418906437497985ed0bf6197c62e92408ac744f42b1523b803e4e52916c3ad10b948ae6a8878f1a8212840bf85ac9fbb12847ee520d891a4832913c537025620ba908c01f09364e728b9c01f242245cc7f152258eaa158a905c45d0cb1480e8e98e24a3b700948ed51f3a3a637a28f4c13b2265478621090b0a3b7117483951cb88364f7460988a8a393186c58251bda5763cdc7d543a7889e0e9a86cd0d923fd09561228254a357094c7c4518f8f1e168a8c2c45508963dda8acc4a1241545266ef85bf1c3d44d62df85b11bc944b62ec8c3699ef055c8e5477f8f02122467b85130efd44a647a868a9a47137c266477f8f02348a3b6c76d0efd3e962df8fa4a22717047c85101845a087a80fc6c9203d135e26b8097016143ee60f8c1b0c4e2eba879c42f0bda4eea7f2c6071fc90d06108820d060109861308340a1cf124c94450e5802e07d418050db9ff645b2792c53d02963c92866c7512225431e23f857aa18b0a9414c821ea11f04cc057506f8bda46aa806d08f085d1b2e6ad86d4857708ac10990b5201a077c40f86fd0c0a1b2c21286cd0bd245b410f809504c241ba134c30104d20aec136c3c50d4509a6134826ca16b0b140ef50ab894205fc0384fe58ca23f92136c26d0601429e1098550806b0b1401a509f84ca43da848c7a504ca44d2834d0830f313afe9428ebea09311549fb501188b2112c6d74f6b8106098c7b5440381064ee413585d302ee203c90d802d0942100a7ddc13324b1100e0749183080648ea7d4c8b124ad3e6e31c8f7984c643d27b5d07707fe431279dc08304c64ee279cc5b7094d3c4e81b81e28ac33f7c2b042b5841a097c15a4edf81164322617c14b185d3a2631d865e9d0714d42ad4e7fa832495a73bc4690ab539d63a78b0e9ccf17b48724dbd915642248ad4d658292075269fc70b0e1a1ffa090c16f024120be3a6882e9a47150c0a285789a3f0b54a024d19827e504a674c277285643da657c1fd2309325e2da91e898ef07bc8484c318756348a617c5d92569304e24c93d6901b081c4064ae1884a005a497c5d12251218e2258f788a73190c29c886291c707dc30d48e18f324b1c2e248cf81f633a219dc655043d00d618b8300803b00d441a833b003a00d4223865927e1233624e93d6867700d441a88cc826f12840bb807682434a6419d813708fe0482466c01d006a38b46f988cd1a9a387400c8fe3040e4b4a466c025238201fc0808e2b1c3a46e492e8e2e919709cc07483718bba0dc244cc0112371224e16980b891234364253401d806a20d400e48799dea1834785483580f608d4896481380a614dc477480f8e221c342d34633845211963aa8666888b183454e40b384ee4ee200ec455003a37e486d801d1bf200d46a280b31bea47046fb807f004a48dc4588803237221dc6fd81fd1be217c41d3c60d0c6502ce01a801d1bf235148e08df7092a12ac8de8dfb0c7647046fb8c7318ea106445493d71b8a04e405940cf8b7a12ba064c277019243f200ec0cf0032111400e801b1e71007601a80cf074e111440984970926389424a8465030e456440788ab11c212bc41a85bd00323f8c2f88207112218dc01b8039212a0c5400e865f0ea6412241ac36f1c6520ce0a48f3a9027033c45284448b231d54096855e8a5f007c2974445888a124c71144459a3e388a1d3c0cf006a11141d3452f803239fa222c8a5092e124c712869b24c10e9e1d38e3b1c46125468f43a7a07e13b47118493252e226492f436f8942431a067c0cf1aa631246268035084e10641b7848f1a9e0e9c008801b005600b46a58493088a354491b88ab1152422444a84430c0e14bc6aa863b10fa23646a08f6b1a8d14be25182770ca243f487b86a50466409c3d390f311e51116016802b006a03dc6a78c491aa63134213841902ee40242e98d410a6e11140e981cd216a05246ab87890b7a1d3422f8c12888b350402984a11a96124c00d8069095622ac454889f2236225431c8d55065a087c222823311e50e9e1d38d510b6248dc45588a9211214bc6aa863b10fa23646a08e751a8d14be251827721fa43dc7dc918f266a08cc08d816b1a8e448c6a0812d13250e9e2508177201201dc6a083a70926352a1d3c4ab115221f413b8d5486df033c6a980350bb2052c07b8ce909be42bc2bb8d47016202e43a1822900220b641d38d51092a4b74844836e874f05dc29e892f0b52073c86683a18fae40420b8c3a704320e8207fc0ff2459033e0b880ce86ef46f435840cf806a040406791c106ee00cc2978591191e31e464885b104521d542f884a721b2199a2c8c02500fe012c10a820f213201bc13991e08a5f109c36386d10da64fb463b859119190fc61e0840c86ef009401a807f0202012c10a820f0cb2033c8e0842702920b5405780b90592139428981cd03aa426420086cb191e)) (q (ReplayFast.packedGroup 6 0x22762a2854708fe127c3d286a725b219ec34f876f113917962df884b115644f484486868a5f014c24985370836227c45488951b3217942289297115a422c445913d0b7e04ac2af855d0e4e12c4371880b116a132c00c852f085d34660d08351192d34360a08fd299bb00949db4665a186199266dc2cd026220ac42c4cd78fe241aa665c18f24d10b3e18382ce8c8f191c2f542df803e124c22b82de998b01cc1e680708e5f1cbc1984cb38bae4dca658c0d9012a04ec0588065097e089c8bb8195220932a60078d00992b491c6cc4c89858e08ac10e432f829603dc19740f3858a0b24079908e98db05348e24c65858a0b248314bf78a920b1c1648bf686ab0534992413982720d52629c6450912496a558cbc31561300e040801c9563325455891d319b92ac65588bc71a192ac600780f715612ff603d84871ffd2fde0b78124959718e4943400f9596003c13e8bc3003a31ec5ef8acb17d63274624924d19012fae163832c97d3128c7dc911500e92f0e1639328972b08ec56dc2c725412b2e56a8acb15b6003c5f48cb304fa0bbc172802500f242cc85880610472102c6718ad987ba250a565cbc321622b2c11a8ad89597003c13e82ef05ca2e542058adb1ffa2fac6598d0d19c60f741148aca97d73ff45f4c00f178f09f400e4bc3858e48625dec3dd13152e56007827d05e20b94162824b042e077a5a7c06108e6119a56cc2c715b12d1e103917c95b708d48f082c71fda2b66034821c95ab0b1c9514261849e0982569c6d30d8e0b14120912f0c0a0792568c4e326152b3e1179230958722a4995438782ae0e1a130c2c50c020792007c00f04c2474c6364ab189c61cb21c3c78127a5098600791d31902474c13082c7070d1e1e13784a30c8a1aa43504387a13e3272179c14306a9003e665800f08a211246298bdf1989003e0078cd709be31cc0a2c15525c1003e0078cdb028a32c41629237115631cc89e8821168e33040978c9722ee0d5c25f810f070e32a2007c145001e16bc65882f319ae1e1c6298ccb092611448cb8c73115622cc89e883b168e4ebc6608ca9025e14dc2ae855f097e0d849b0872c8f0f1e1c01291e1198a0074639848d00f2017a3c3c00f0ba20bcc66b800f19621b4436382ef05ca104c66f8bdb1996144c2718cc5089231cc0a98cc10f0e0f843a88bfc85e7172c0074145969e0bcc66f82ef05ca104c0078cb1058e0b145ca8acf15a22b4c1d583e10a42144c28f8cc115622b5456c8145031e48cc2ef8ac327c22b6a5cacb9505de0b941798413001e32c40468bbd0b962d1c66b8cdf0da21b1c1628cc10f0e0f843a88be4977b02342ef815517752d3e5ca845b18a505162e58b4f028a0d525cacbbd001e144c5ed42f3801e2f0c5e38b95011a314c5f4851305e6145c16282c919110bce179845119952fa65ca8bc3011a2f1c0078be90a421cb25f4cc53058a4c2c6628457070e0bca5decbbd27d92f7e01291e097b703ec3964bbd858a10845de8a0e972b2f0c03c8c7285e7336c65882ef05e60b14654818502c62e525e3c5d1001d2f0e00785d1058a003c5a78bc3070e31ca5e1c2c50a26138c5698bbd998a11246654b4f99b632c417782f3058a32a40c2816315852d2e372938e801f003c639415fa0e20b32007c00f19621b4436382ef05ca2d2c2058cc11fe6335c2df815f1ffa1e2a565c23515952d2e3c9800f801e31cc5a3c15325c2138c662801d0a87094484d43558a864f42104c1590f0209449e9400f9962003c2df8cd70b72336c29e85c319be348c658800f0b7e335c2dc8cdb041212940464209a00a0074662415f858e0b140af820917ee0d2c5f44209858e0b141a8836117b5057e16382c517be2fac1ab8c02801f330417782e508160b1c162815f17be2fac51f835506a62d3c0078bc682bf0b1c16282c902be2f6c515835f06ba2d2c5e18055011a009400b415f858a0d2c1a7834d177a2d1c50a800f80aa4fb4046400d9ef2020431d8fc5092e003c6a58c8318fe34646328e1f2292212c45588a9115a44f4845845b1b7a380499f8dcb10fa14dc09592891f62001c20f800d083a15742af815f0e5600dc3718209040250226dec0811a96116c24b884b1156422431d8dbd0eaa089c32f85ed04c6087c239882498cb125c31d8d2f09d241e424184470bda12ac455908918ca197a68ccd4b092e2294707400f9f8a18ec7bc8e21266222ac454913d21d2383c0078e1f263e380494c8dcb09c64f22007d3311152234445590890b72125c31d84e920f2120c2f6865f0e8634646e5800f02c614ec09385930aee1e442eb8e26a1d302046a590e926614a66095800ea51304aca0a5261801200349574fc59ef23872007cfc5119a003c8f2433f812a0cfc9fc5225825e4892915c7130a55472e3bc809ca2e3202c45a84ca9f571bf436a4f979f2e16d47ce4f79a3a609840408d43249a3784130d1d304c1383643e88a884c345c4130844709c610d42398f7884c345c41309261010218347068d4f0b7e4f7445588b1115223d444a8fab236e002427692890936106c31d911b10fa1a2c2be85332455383604092890c7641e4274808118923134210826321ea195481680971ab6005c07e8d51005a16e48e58e0d1a814a268bd8d52a2e34984227926104c245c2879c88b21e545c6306917b010235248b88d52a4c3) (q (ReplayFast.packedGroup 6 0x102c115825f067607d49404b1f86360efc07b840b203e4a040539007045611fc868454b98e2323c0978c7883eb0bf416c82c5200e11ec39f854b03ea493c36a81dd03f24e920fac47b08fe493c0fa821e963b2c7458f8b670b1a2dd258fc5890b0e2db258ecb1f163a16145924d798d4a1ac2661ce17045237fa660c1af23ae45720f8c1f1002d20fe434883e906f471400e44d19bda20dc76d801d09a23ff241bcded090e45546f6924515a113468058ded213e49146bc8fb7013a3b7426886010a5d1346228841b1f6e17b47908ee109a23b8c92b925d1152089c43e85ab02763952268c9191f6e4c2c24384211986330441b8d93093e134424085450a8e40b2268ccc31982134241bc8ab227a3c84770930b097e121c2d88535106e1572790cf2120164912790cf211db64e646f6500b80f237b20a7c14f201542ce24590ee9e4337b403c8f20a13f3b6c790cf211db93f6e3ba8c2e9e5b13a48924f21813a35e448a8d792466027278bd3db24113c563258237265219ec33e85ff0bf2436c39b91470daa152c2404f1180f20182786c09d1c023c3478880811b153c4692692851e453c3604e8e010926195c45282bb1a8d3c1e0fc8016969f08d45a74efd8e721eba778d0f504560cec2398653205a32dc36a86ff03c93a6e2518fda9cd3176c3ba85769cc311cc91a4dfd8ada0e543c44d278c960882670c73f22d9337e29b80532421199689e90890cc915862b088ea9767337c5d9861f1769337e31686271871227e0a985428bef08f491844d9884217dc8ec44a98952111c6fe8f071e424362254cf071bfa12a4788889f1de2121c26c8cdf1e1a0554274853d213d337e26c8dfd047a227c7788dfd0b56051c74d85bf095e37f409d8e61028e3a6c2df8537024e136444f8ef1115644f42ae84bf2321136678a8dfd113e3bc4243842109523c4466f8ce10942349c786923102aa13a483c853d250e15ec2f487350dea1e1436a839909b1349e6fe90b31d3612a478893af1cc2227c778812b0a6e16fc69388ab227a157c3aa81ff1b13054c8824d279bfa42cc84b8e9a913f37f400e91c51bfa42cc74d91a51e1a16fc2548f11275e398409585371dfa4a74455913d0abe1d0c02984190926227c31c801d091a349c02a80790cfe36242f680192019349e7fe8dfc958716fc88544a989523bf2342d2af158512a6783912f1e2e3cb477884a91e1a34bc22e924d1b1112a67838f2d1de245248978f170b6212a43428f15265622a468cc89524c24e5a342d1c51bf912a62d88d271bfa121c8a48499024e1a1445488c7228612a2342c41b093244bc78b85b1024e37f40a981ff027639840a38e9b1a32058c8a4889511a201e42c98d890d0a11449a84d1982c6014c466846b1062231c68c4d279bfa121c8a4912f1e2e106c7f991e91fda44cc9a08f0d1cc2049c0ff80531a4e39a2796cf071e5a37f47fe801c9e5b469478685b1089245246fe8499246e22ac45488b3227a2084468883b21663cac74d91c5024e04ec64b8f2d1cc1469668b8dfca29337f429a8d171e1944be5c58dfca1b32b4477850b3828e2aec03d801d22663bc279ed0370a613cb60b1810f0b26067c0d083b706a20c341f2887f0e5f219c3974f25a1b24caa790c4491df93b5e26e8cf89d47192c8b64e69847a3c52665c13b23891d860f7912e8ebb1d7435d876087db0b1418c830087d30fb416d83e8988b1f643694bd986d20d645ec4bdd869a0d941ae8bdc9883332c6208c45181538262418f249b7717748d24ccb8f1e45225a5c35716951e361868cca841b08343c642b584560ad2609c41b1825217e0d4885e9b2b16fc76b43f9847e0fe2698c3ab270533c609d922299af0c8c66b4ad3812a484a375cffd15a50b3e37582ce8e5f0edc397487780fe21da65cc00f197133be5588d309963195c95b4669884219a2450c49b114114be04e90b31e4214bc7018e088a5f14bc7518e0921662ff4790452f9e5a365422890b31e42382424384931e7a465c45588b1115a44f441090a32116138c21a9245040e2d1c01c80050a5e364c6588dbb1cd114be79684510926465c4558e0919e233bc9d7852f1cd13cf68598f211c123cb479e91bb0b7212946c944398162004421c52cd81ee138c85650b3a1663822963c5871b2546ee26d809d08a200bc6979079248a081c25788ad2116382401c923102aa0364426427b99ce09ec8c151a5880e46927a1c41b237520b624f882c9e3f09dc0bf8cdc9c0f115404e4d939c0e364c03c8f1f1ffa3d0a78fcd930cae300c78f8e031b254aee601916b80f23ff27a2d16b23893cae03e801c9b27381c6c98b8b1e89364e04e8f2b1b254ad604b902ca547094c89d52478946491a795d24d1e554a860ee80b4904f18ec41391fea5330f8c0ff525b86564ca2923d1b90ca209dc009848100ea046c87b52338926486622693d8a3fb08cc11151e18c1a18ec24d868ca2ef47f40f046d38d320f3c3d8461d8c3a07dc3698300a29331048a48c458f8631128a4c7bb181131163e48c44a25f0f349d95115852a0c7c1f85105847216aa19fc54d067d3e3e03d8f8ea1d313f429550c38bda4ea2859d1d30039427e9d485ab0cea15ea848d3e70af1423e24f86a50d421e9435b4fff81063de27e2c02521553c962748f249f07111c9cc4dbd82de3e0a6ccc49f2121) (ReplayFast.packedGroup 6 0xb247eb4b1d97d62f0c3584ac1890e4d0255fc95b11ff1f0c4ab48e18c4a2a5241bcc0317be34020a6c14d2265167e2cf83d101a61ecc36784fc8bfb0ee405e885c89b317f426c482d9d2a2dcc74946cb8dfa0b1400b935b278619363a091468813102495945e987820a6c209457787820a7420943b387660cc225ec3c50f6510c61e287dd08250cce3fa86b686374ddc9c742b798060232115c3c3078201ba01ec03d00ed081614e91a6806b0b5401a41f588de11f433f409f8e4a16241de88e080830ed4199403f8b120ef49bc40358636081401a82f50d9500d610281f5063600d45bf8b25078620dc053803f206e144441687f30fce149407d8c3b0082077455f8b3e8083085c5918b7904562cd201fc0a7013e20dc102803f097a11bc00b8b25106e027c2f480a7040a00fc32683c316fe0adc47f804116a90ade05581f5106e027c2f480a7056e081401f84bd0c9a2dfc0ee8ac10a4215dc2188b2095832ca45a48b41167609fc268464d888e305c82b864c807f400401f804903b62ad44ca862b1336005a4cac995002d2ad64c68016897b17a40538837040a12f460b8b55156a09a60228b1c8083010458e826891ff23fc5d98b7a91ff23fc598861f166523fe313862d16ed12f615b80ab040a23fc04f8b2505f200d40fa8ac120ae2cac25e804108be464435844bd8dfa02ac162801715c211ec23e850f09792cae2f4809f164a0f0c5bf8035040a2cac00b8b2d88ea4442595c041094601d458ec1c301192b0637e81dd040a0adc0538837015610d4326903b23164b6456048ff814e20dc59092b1056e00d410285210fee2b0215bc837014e081458e8b21056e400401f804916ce23fa15bcb7f106e029c58e81f5056e2c8e5a886189643076c82b82b6963b08143f58ac080df00940374b1b890a10ea55fcb8506b22d322f4c0a70bd22afc0e18ff2957f17a410280ab08222afc3f58b6f0aed2afe2f48837040a104455f85d716e12afe2f4854f106e02ac2d785771fe648c40e181d725ea47143dc87e70fd62cd45b18abf17060c4c8214abf920e416c79584c68bd317a405391c50f121fac3f3914d106e081455f8b1b106e186415b4b1b8636010c10b4abf814e2afa2f4c2050bd22b0607b84108bd302ac59280a71bda20dc1e18b7f006a08140fa80fb200217a429285230a221fc42d38c3b163a48145bc81dd16ba2d222f4c0ab0bd217b460b8b550a42143c5978b1d16362d945918b8916d61b9c5604b1b8db618b45958b1b16722b0459645e9815637b416c91c50bd2193481d8c1716a919365ab864c8bd302ac6f685210a1e1fdc58e8b2103ba181481d80650bd211b46bc4b2196f62c845b08b7d165e2da436c8ac18aa62b0260bcc170c5e46ca60bcb7b0c622cc25b9c5b50b623a425b7c1c71f7d23de47b937096ab30e45aa4b2f96e62dbc3168b2e906f2c941e181f5024e047441b48ff91fe305a41bc837040a071c20887ed024e2dfc0fa80ab1caa3a1c2398e6700c93a1e0fa8b7f0442399e0ee8205106e071c20887f50fe6075c29092b09cab049c4278409044920de0938b2507862dfc0fa80ab01ee047441b884f1cc208926f6d221275120de09380ab1caa15dc0fa8b250786047407b8205106e1234243801d1bd920de093857700ca07749d488371bdb399c6f68ead025239ca733cf1d1cc604ac74e4e559a2e049c8e286f903ea1e2c39984669bdb04bc0968e4899db13440968dc4976b11b423885a891d323a46c94b25840a2c925bfc20506360f043654909835e0f0c0c2425f84be4d6c112482d8fe240da329cf791bbd102623990c6880b163498843f587ea242429743f58ea21d3c7b3420583ea02ac18d82c5040a1c2c81b85250a46029c1fa8409080a1fc43f38577013e0d0441691370ca6213c09184772139194e5ac8999166a194c3148b7e905b0814379870b058a40dc20283f506820a9c0f08bb50bce20b43298c3d884218125dac29b068200b40fd4b5da0924b047ae4b4996ba2d241ac8b3a840b07d4102829b054e0872336c66d21f618943188bb4905b029c04f81f520ae20b4329847b024520b614d82a70386497c82b864505ea07e455e882d030a3ee215bcb83257a2cd2102c1f5040a0adc154821c9877169c58e8d9296af2d5c312863116652d5e594862716ad12f625e87410da92ede2108b818cd6181201ac70d078a00d215bc20519da0adc61d81dd16052436189820b121a1c625b3c09f16b72b8430c42699d0e186a102c26919da0a745ad820515912d6e1e0870f03ee00d2134c269053a2c32336d0fb187a18a45db426983ea09a410e464d96b62cdc3148b80886319b4218848e84d333b461d831b058a07741548a9516ce1c3c32986190c361934251826899db076c15682af160630ee0fa8e67052a0a8410e48ff91fe330460d4b6d96da2a9261ccb290c5a2d6a60bcc171872189461d4cc18c5630f25d9cb810c462cda5bac47d04492db631689d296cf2ecc7d98c3a964b0c6c365c0f70815194e0fc924e867700b48f3422b8c4618bc60d41f586360efc07b840b045607d480f825f067507d6592831b077e03dc20582d9014e07d41628035228e097c66090f50ca61b2a592c3bf01ee0c6c20580a719da0efc07b831b081645ec1df80f70636102c9428b1f98e232640068ca083eb2c7c18d83bf01ee)))) (q (q (ReplayFast.packedGroup 6 0x1bb46128523182a154c38e86ef18321bcc5f386d70d8e1c2c42888591012219c45c891f271613145af83c90d7e2f5c0fb8491183a188c5d843c98e361bcc5f386ed184a0f0c1e48bff17e644645a546bf8e361bbc60c86f317ce1bb461286bf17fe0d8488c85f10eb91afe9c9834906fa43ba2c9d12517ae1bcc5f382bf0dde306461286e3162e0c1c166885110b2202480988071172247c36284f50a1230542a980e70d7e17c43af44f5962e1b8c25f8a5d14be303c2948709096202fc48084f5260616bc36084990a6a46c42c946c58de62f9c18382bf0d8a42445a68c1d182a142460787090bfa079c30c4201a06e2f9c18382bf22520ebc0c7912f181a1bc428a85030e4230546078bb10e12161c40b8c2506c21f2c3c69023110608044304817902e0d241af834b16be2fcc2b89172a25f40dc5b08be6a25302f40618b170a22303a892d03717ce1c2c1e0832316d61b1c36286f10dde30348928bb1052a07bc209830101d2061c05d8b61162d449660c862318464a3c60e51198652148c8108c150f963092888c56d0fd2414a882d30d120e40a499750fb8ae2310a878c0bf16c12d0608a83c9168143be80b8bf2a1c706e489050d9863e0a8420550d18eb2057c48e50c7875a0f9285dc3170716102a5bbc0c30b0e1f345bb830f1106413c46090ba95e32ec41568af099af1bbc66b50c388ba014285dc4f30d7a1c6236fc6df0f82411682282cca16b4dfc098882b10dd1a4615987e120ea1a4284fd091102a4a32818c6f116d540be38482e3118613da0b2c10902c9403e8ef80768e770c1c9c245a1821240c211cc69104720acc3f085a10d22427434c8be88b431684348837b205d16861e282b30fc23f44348839118421ec42d08015015d168639c873b05661f846c385a1201d427611d86b2a1231c1c0f685fc9fa3070c7e85075849a1ada81dd04f261940c605e81648d230acc1e287e120fa4bd40d986910d6a40be34c90f6a01f120433986b2a0170acc3f086b68d231cf481388f30f6243c42a480150d2219cc35b4c21862e0e2c20641f78e1e07dc18046a38d3e07dc3514bf197f630841a88bf09a3b208c68e4909818e2422803c27717d13f5e243807926813f360ec821e83471c440d14fbfa50a468400e4fb984ca4402248c1ef092110263c0840889d7150439a857a88134acc2758408839f05dc0e74fb385aa08cc99e4f21867a4cda619cc33186a1f246004ee38f221274770c60d225248ea76ec64b04764aca66dc55519b53a1e3e38553169539b63c084089ccf0c5c18f81e29cab11f41df83c10449394e3be867c9ca3010c05a4e4fa20e39360008c389c97117c52b4e498702088a723c77d049a07d2722c23703e937b612693ba9b87054c7e94d7984321d026acc7630ede451a3bec76b0efa451a32fc4690cbd33ae138900e99a308f413b900e994f08f4246864b0cfe471487f932904e604ec5a04ca5892611448cb4c89819613f20b2c3b5210a0594230c46110dd31ce1d692648d831b8439385e30d8130ee2d8853526ad22be2d88535115d30e622791bc982f436c33e4bb38c9612342404b898fba1ec25c2c72b0081195613e8655044e379c7638b8b1db23fb403c8d75249a3af232ac01d1d610cf632a833d23f913ae23f84eb2175184e5c28b891ab22ecc6e18613003a3922309c613044e121c7884bb39b862e248b58d5897132ecc7248b891c992ece5d98e51170a39143098dc3045236247234bb38c26089c32584852652180493846138c2639325bfd0e3094d184e6e18b7f1c92121c30992ef1ab12dfe30992bb1ab1184e6538ca516fe393c5c48e491662437426d8e511c964ea448a85ed0bf622ac62e90891cda184a5bfcb7f1c922e2616f8e4a96ff2e1472284e323224ea47258e510bda24645bf88ab1c8e42242324b85970a02046ac4b859c96393492692851ca52e0e06c8b2496ff22ac45890892146198431c8551046607f48c34b7da55201c2570cae10da92dee2a981910f7a027a5bcc55706d62cea5bbc30f0317062c9344b73832a499245ec6dd080a22f438c4b6f861e1b740c79075205e0b325b4c7cd16d12dae191906a807b00f40464b69861e06649319042879b0f348af4491879a12425b3c6e524ed2d9625884ca96c7066c1f34b61859e40bc9894b5da106205235fc6bb0d7e13225abc0bf01c92d561c693b0925316341de840526f2230c4944b518fae0e3c2064b4d817a064498940e3817e038a5a4c0bf096213d481880e296830e246754b3b8dc60b3442c88091172247c26486bf0eb52ce677e905f0cf92cd622d92569667125c7534b31a38a122c3009191242e15c485f4b2f897e430a595c25102b21e048484b25816202d416a815a96473cdc21f4b1d889a4c5a3cbc21d0dd7098c644421d858e33440078c7300f62d3a044c089044e2b6c10e8beb0d6108760448227058e0872044cb1d011245ec67742418942173c0bb911881132c8c5928421163a1e5c044824119021bac85885ed003647fc83d9396964b2c743cb8081011209045924797963a0204044879723a62c9631d8c7b1f9a31223cbcb1d24a602040448c490f2e3202591cd13163a020462d80890f2f18ec91d889721124514375421da16a0a6410e46eb8f2e0a949f5408997d632745f58b1d1a6a003c04486ea9643183452a42c9858a) (ReplayFast.packedGroup 6 0x1ef45238a8b039213d28b9c69921fd455689b89e0a28b1084023845e9baf296452d87bb14c1344610286b48533108467f860d1a21090e36289f684631084777860d1dcd08168a2915505324514118866b0cde109412186151bae021c340820522e644828b7d16f13dd45ce899915f0c4e45ba890d12113ad45be5558365148d248e4918938a2cb1084707860d1c31457e2108f190c1a3c8a14cd145046219ac33784250486185414c91a6a2bb117c290804a8533021c14c829d0d02431a118d145084a090c30a8dd7010e11f41188a9122ba07d486d821f04464aac14c829d1546273c52187c50f8618bc5418a9f0a3e29528aec2a9054a19c452189cf218e2a8431787cb14aa147c54151558532469a118c47d08de4554118867ea2ab4514043847d0ce2087c14f8299053a49d48aa89cd14822a6431386290f8a2a54529851f1501455621080130c42187c31189c513aa454e22f914d8a4a012a8a4c61f14b1451613e879708de090c2228dd708ea3c52222c4250c2a108467f84451a21450e5528a9d177f189c4e94243977e1aa481b8fe5064e090c0ef4fe588fa11bc810906b0dde19da363c2e50d8e41aa5dfc4750d523f946eb827d0f2e11d423e86a9257211bc2128a9d10a618645b686a315262efc23e846f084a11d449087312099375e043847d084211d46eb91431a221aa495c5143884233fc386870b0e1e183454f8aa30f86290c1ff8f78a18f431c550513793de18944f3513393de279c31389bea25f2714894ca591e43189c52a4dd7848e11f42378dd701121df433f84231e4144963df8a46a243270c3e489d4a18f2a7c3e48a42a023117c71cd2c51bd728e452c87c914b5375e13e87971ca533de5548aa50f862912651caa7154a1f245224c0d981a2a22612c959037e2a32606caa70f8e2a925a6c47d0462088a0ffcaa90f7e2a9a043c421010e386c0ff80871aae2d3416f8e3083ff07fc5a6c0871c4d07fe0438c2508de108423a81ff001e2d3470d8ca30102300c7df86b51e292d360438c251bd607fc6128087001e108400a8e1b194633dc71c85bf253a22ac07d8c0d227a375c5a685370aba12fc5924cf7802a33da606c01501f604f419f91c3228d2c86009801526cd2b6623d8c0c9247189c4ab476988f611d491f4191832226c40cd89a8848b214c350422f90a6270a0ffce31010f431c0438f2b08de0184117846f00be01841228c251d9612a4949894307ba4b8a043c245184a3b2c043920d1246446456c84a8810f09147bd90c7084a10840ff808720221da4354845f0c2a2c847d14769848a07fc124889f1a7234ec23e846f084a11d433d867d0dea1da48b741ff80f2091444f81ff0952309476583dd0822431c8088da314714466237806100be483494943898712088a877ce4903bd43268fb8a3aa18f09142108f6295b32b640ff4d1d80aa088a122cd1d09520914840c07d241941663118a54848b347412284a8a097412c1a6835113e1412e4ef8359149140d681a89df06a6283281ac34d0696276a0c8c191031e28fa76fc47d04450916237801308ea01f4039806100be0a3c10c8245128625040ff835112b205543c44da388423b7a68ecd1d04fa368c35b4eb588de01841c8805e9b4709f468e8cd10d69347675a8d1d113e368a68ecd1d14ae10844aa8edf80f2117a75ac27d184a108476f801d1d693b7e6d1815308de3f4a6d1c27d184a07fc20883dd1489347661284211d82112475a4c25984a01ec6128d1d1c62389c03f82df1aad34762108e1b08de471a612c421184a3d8c6d193e91a3a12a400990c89ca711f423782471ca5309668e84a900263b7c6124da3884240d48088f5908a2368a81ac01322e940ae2108f389a3b108468e8f39a58a4fa268ec01304fa255404486b70d6a3ff407f8ca3237d3096210901127d1307637a86049833262c511835b149113662509152890b121426c4c15817e0c5482c871889cf0bac84044d58a7a108427384d51a39303e11b93be981b005408f838502492ffe2b980ad0af12fce09790cc97cf4d4c3404bd7892a3ce25e8c6a320ae1a7a5d8c547266d2e763148bd096bf1c2c2934b4d9c72375c0958dea8d771aec3cc41f983f21862248c6710fc61e22192c32509212d2e39886ed0fa21e1259dc5852106404c9bc82e125912c5e2b8916495e30f0c0d4840a94bf0c7c157908694bb1eec392927e916f0e3c3f58317053a0fc240bd02b218d1e361e0829b03864482168c23305a11d7e39b878a8e3b1bbc30246c5940e1f2450240998db2499438c82e12095009e0138098818f031c1e8859b030a409c8f585de8d8302f41d7885c8d7f12c407188b70995164e36c87c70e3113d61e08295082507de0fb8b6b0fe2308a1e4c3070dca0dac81a42018fce2daa0fbc6f317ce1bc460686ed184a1b0c38d871d03ee2c5c1008bff0b260d241ab836b17e62d7c1df8347081e2e740c3912916c108063798be703ee2c5c18386f1181a1c6c15f86ef18321bb4612820106c249e442888591012404c45c84f50a1230542a987cb167507de3788c0d03ee2e743768c250a4630542a98511181e1b5c89492e883ef1c6c38e86f317ce1bc460686d703ee0f245ff83c3035e4e4c2098349059a0c1457843c98de230340fb86ed184a1bcc5f386ef18320c0c1b08ab883ef031c2888c0f0962)) (q (ReplayFast.packedGroup 6 0x2d2e102898b010e004c23a92531696266c3e687c31326267c4cc92751f7a01da5a5c2051316494c0fa8087084a108c385925d13261f144cc899f01121db45a5525d840a262c92980150ace148c0585253810e11ec2378579133a15ec3e485151335493e5528aa90f762a9a922c7c1154948fe0438015015e02dc0e3851d181909b623e8fe4827f11f423a83c104d904f609d813d027e103c9b783bf276948d6237805f054e019214ec2a905393ad62378eb500c20aa4208523388fa087a910c0bd16c144562cd90268e2f00540578517016d081610287171cf30aa423e829d853a087a46fc42511bd1c5e0fa86b704090e2e491894e840b2554212838b24420a9c38b861903ea48cc54e847d246a44541028e78a46b45cc5df8a930dde2daa919c2a70d6d48860fa922105661ada910c47d25fe0e2c0fa846f084241f44f68065198637ba1c5c47d04f20e2a5b6c9d714b618bc54b43a595261974553438b83ea00541c583a505660ab416b85e9206e2dac37880b68bd32db454942d7884a108430282d703bd0e961c5922108fa0e9481092230bd2087a911c42505d20c7c30c9142a04307d435b43a5a06e0c8c81083a5077e104a1bfc08708fa087c11185e90d320dfc1919212871707d4153801507260e2c9119041154e02bc04385231fa22a941e287bb1551488e00a8393054e0e2c04380af016e14747e883c52425488600a81bd038648841c580aea44311f400a91fd015d485e14d90f49e7303d479c5213a426485c54787bb1519485e3e087c7155d484e5558aad0f7a2a2a8fec379044516864d88993145616844b751f7802a02d28f5c425251d47a60848e62a3cf479c55787c51519479e3e587bf151d477e3e587cd155517862f08aab0f9a2a328ecc47d08de093433e51bfa036088a8decaad0f7e2aaa8ddc0870bc21f243df8bc5155946c60438a49148e1eec3e38a4b178a28fa76dd1b11db60f8c74e51b187be0f847464ff5881a3f961bf839304453f564e9831f14892cb63e38a3e8bc31f243e58a8a888b25e43e48966864f1d0499b8e46840b0efc11241f583ea0c9c22285e10ce219ac1028694916f295442989c48d2b109454f885303c1081619385e10cd619c404481f5040a11f4237842508ea1a5431688b70e1a1cc4490877d1faa079246fc6930c2922de33586710112021c35f87c3045e237c45b8b2d0d6922de45b81e491bf109438786190efa1c5e1748ff48d7f1094551885313b108be212822f14851a563358089010e1094548870f0c2a1864349877d05d20bd454c840d0f8629022f0c445064e07d41028087084a10842f081fd0d7e185430c86930d2a1c546eb845f0e2e18b454b87bb15311c5e17a82e9010e004c5558aad0f7e1ef45238a8b0826072407a47158c5e18c454a469588fa10940fa8327088a178435f86150d2a19bc10f46bf810e108454f8aa10e2e1c5431887c714aa2a0c290845f0a26141c4b9802f14d21afc53b45e1888a0c9c0fa8205010e178454f90c71542273c3dd87c7063e2a8c54190870392253a2f0c4250bc218522fac4251522214c4e645e1884a214c34989d513ae1eec4ec4445884a111442990391e25111619384450ce219ac83081e0888b40dc0fa8087002a2a842f08aa30f7a11122f0c1f515420c9c23e846f0bc2290c66b867f0d22253a2f0d037010e00543e584459506148c28a80b4864f021c22281f5040a109454e88530c320bc417482f51fca2db42f08a45082610343be8c0d039225520fac1f5064e237c2fa81f5088a0c9c46f8bbf0cae108454991bb07e246c28ddc47d08de46ce0ec867c888b11f423a92b9088946c623784750efa3c525dfcbbf1549237e7f2832314890c9e0fa808711be40dc19381df22e62a4c4e986750c522a9c52b87cb0a3e2a228b9c62313a5237e0fa85e10beb187c55245e18bc22a92193c3271fc917861e98657010e108421187130f86328c5498aa90e1a1cc499b83f1956234020fac08701120fc48b985e103ea079483086f911be462c2fa861f0f862a648d2c70d0e62451a2fac3f122e617840fa90610be9462e52391878c3e290246fc3f10bc245cc0fa81e50c0e08141c790550d6917868b983f10c0e08140438671049a178430f8a970f921ad482a8a408bc345cc1f885e10beb23848a289568bc3462c8b981d7049a19c41f880870842178454b8a170f960d845408f19013a147c2278a528bc345cc39086d72316075c33883f10cae021c00980150c4217842fa88df1012461c8a2851f12b21f2c9b35187a30e283c5b3c30316cd462e3039173049a081435a905503ae0fc45238a410c4217848c55055a22a4154596518b840a195c23e84750e421b5c37885f511be20248c5908d222a1a928c5ca0d147228ec167852512cd461e54b862114b5452630f895691c345244708a52a29318848a45175949a1884533517387e210848b9867122ea188c3138629152e2a5452990370a32285c53383050dca117c2868525005e29d435f8970a2eb273430f8f1313a945ce0f083f1840a0fc435a5125808a02d2688c6270c5229621f8d0ff1a2219bc0ef86810cd608140438699224a0c5c1f88379265144968908627155644945564d119a224d4c3358607010e11f423a91730d4a45d44ad89590f76255a8bac087084245146eb92c50c4a08545558aad0f7e) (q (ReplayFast.packedGroup 6 0xfd4523808714961eec52483cb0416049c00a935487eb021c1028399148e292c3dd81b114910e66043820b070607d42108013038a0e643e18a3715520d3c044805907ea1db435b8f0d1dca1aba3b6c4250842108c3b692ed0e1e2a6430f8aa287eb06c42b54399810e071410283cb04160e0c1fa83990967049c38b43f58416049c0fa80150f120fd49aa43838416049c10281f5010e00541c183cb107a12cc0e2483d810e08141c183cb0416049c0fa8015148e292c3dd8a4909671cdc259883c879740444764383840a021c212842320360e0c1e585e1148e2cb452443cb8416049c0fa801509661bdc05b43838e7a082c09381f5002a0e5c47983cb070620f65e580b68797082c093839711e611f439e83cb0f623ee410281f5010e1adc65147d59446049c23d846f084204240208e7310de15ec4158131031215a628b8966872f11ec00a8123222a047a0e2d1bd0f921f0c55741b183ea12cc1058205010e06c41cc878883630b1437c91a5002a049c23d812308fa06c452587c1147e159c0588397147e049c237879d084215a40e28ddd025237220e2c1c5128515a62108dfe83630b1437c91a5002a049c23d812308de10843e19011146e159c1a780b1073215a40d889bc8f0702dc26f856a8d8b1c343988089228d15ae1058127002a02dc37b820503ea021c3c187170e6240442b58a3e8ad30d3c8f443f5810e082c1028a47054a159c0fa84b3024e00541fa80b089671be439b83830f090fd6152812708f611bc2108015024628cc1a783991cc604244dc81b183623b6c9038dfe873311f41cbc39904450a96093801520222a2c386873124c602248a386f70df202da105c3970ad212cc10281f5010e11f42128421054a181436186f519460fd450e8aab237a0c0c5b388df0da6215c86386c5107a082c7e69120841707b4210828304163444017845e87eb07d421080870ad2081415284250c0a1bd465184b30f92494c8208958854b0e5c2b484b307ea1f541028087084a078c42982a50f9249743e6842510a615b4830858e854b0e5c0f281e30ad212cc1fa87d5010e11f42378421131a15b42b8839d20222a2c39892630da60a9476d923911f526361cb81e30ad2079410281f5010e497c65143978ad212cc1fa87d5040a07d404390471946263489083970f9246f446f90c70e3a188c54a471d884a10847a34397810e15a410281f50faa0fd42599047131a1784651842123be0e5c38e8958931b07d421080870ad208143ea83f50966411c651805903b6075c92987c9152a19744f7471d837e0aac76d456983ea15a478986e9884a108438e45698966021c23e8425084607f43748c3d03fe15a40eb86f3237d15a604386e9096607f461e935307ea153c3ea8b6f16961f2c2b446e98dd212cc1fa808708f611bc2109103206e1c845b786f1054a15cc2ec8eda8dd31ba43ea81f5084a108438e91768dd339245b7823f03ea1adc9a984b3010e1f544c68e4916de2d2c3e583f50a9e15a650d8a8915261ba45b385690a1221645358a79117212c42624e498faa11f47245047810e15b41cd86f9208e4042938ca8924c71f3455250ef8c5a272a830c61f150540468088a8f0f862a2a808c7cd0f8a2ab261ed06113a5265655487c51511263638583f5084a108c363876c8e970d2c166458f95021f3454a456b8f82292a259c205096629040fa84210e96292487780590cba277c2b58a470b1e075c31689c28b1f290421281e310a6163a2b5c74b07ea11ec237856b07ea1f5400a8569206e148c05a474b89660fd43ea82050ada28fc522820514821d2c52390611e251d2e10280870f82292c46f858f8c3e290a259c3f503ea1094210898d183a08140fa8087084a1084259871d194512ce10281f5010e292421080590e961d3c2a7847b08de109430290030dfa1bbc51d8573141a291c2d787bb2702292c42c88df1172172c52184c51b26027431284b30962163a4c6c1f5131a08fc35b90ee931b1f54102847d07123924524808708fa077c9a98a4719461eec5258c3d1f990e2623e838887eb1f544c6847d040a0fd44ca8a4887eb0fd404381f50e8608146518a470f76292c46f8a430c4e448480886b687eb10840fa84250e3a021c0fa842121de0fd481b917703ca497e15286b69c930e5c72450ef840a29125b7cbe703c926363ea8421010e07d44c683f504662dba810c43d15392dbe210808703ea0fd423e90ef0842021c0fa83f508fa2dbc9a98e4903c92dbe04387c90e86081423e8ca3204246f24c6c47d131a1f544cac1f50f120e261ce8388931b26343ea8205010e328c9298b6f132a108476d824b1bde0f8c6ee525d952e187c8635253810e2aac3e18aaf040a328c23e9020a02310841099010a3bf07d4832c425084250040f05021843e30f623e86d30e7a088a612c01308ea01c4039869917892dbe8ef8c24932b0aac4ac498d931a26545a5c1f5084a108438e903703c62a9c1529020932b2f9c81b81e4931b1f540fa847d0f121bb43c18737073a088a4bfc42518791f5610281f5010e262c5a587d5133625fc3e587c5133a267c37687310f0525fe3ea899b1326148c00a851501611f565a58205131607d40438013002a1f243e687c3133a264c4cf89990f121f547de873120ca0d2437b86f912fe26544c7898716de2574290862b1319) (ReplayFast.packedGroup 6 0xb3c4298aa124260a9453785130c4a375a167c2a514de01dc043878f242606c400985131bae145c0289048854b287c16782a5154201dc555862713ad0b3e01e8a49010e01dc3c7924f0112484c23e847b08460c7c15782cf0d6e104c20882f9077e0c9a167c187036e071c4dd922112f50a9603b803d1492021c3c7924f2426109430c895905ea0ba415981c58392104a03bc78f010e071403b82a5059e14541628398859f021c03b82a50a2a29ac0d88a1b0a12147c2918a7914ae25dc1fa830726a640e44e98a9d006210f45a442a5954e1ef45444077802a01dc2928519206e02d203bc56b054a01dc52d42a58ad602240e2878f010e1ef41528a810a2a0e64291851523ed0a9639280870f7a1c140d886e1059e149428f851912de143481b8a6514e60a9450a42cf810e1ef40e282cf088a1db48188a648edb1454212862f138e214c3108a68888b294428a8a4c859f1c9404387bd0e0a06c421482cf14a10e66385847d08f6005429186f3228e1d041df927d01610b3e0d884290dc2148c81b850912d2283c52782a5896207fe15f85ef25960b3a0e2c78f007a06c404383990a2a291451d856b0a3e29042148a38807b06c404383d3007a1e3c3df8399038a07fc28f85150ad6296c0faca6f08522a5a01ec03d03ea2aac04383d3054a37ac222863122411a8665181eb03d2431c8f58242888b2aac0438deb084a214c1d9c625218d0a9601e81f51556021c1e98ca3155e237c8638627224245144ac41f5807a07d42b58aa683eb00f40d88087152e0a941d981f4854b00f454b81b1054a2a341d9c51f14b610a428a8a6e854b00f455788df15421c1c81b8a1f057e0c0c03b8a5b054a1c8428685250d8629f44bd8c45017e066c5039313075a07b47e442a5952e188c4eb4077952e06c4223842914de1bc43908b6c807b021c3e582a5007a01dc1d991e703ea1b4c361872108890ece03b82a5007a06c428a86a10766147c8f587450a120f3c34c86d3178a1ed436187230e7a15fc29187210eda06ec1d787b3138e29a44b58a630f06289a3d9c429139a2a444b88a75145a1e0e18581eb017e10f4160902e8edb27145268a5312d2293c5128a55061607ac37180bf0e1212c416083ab25f90ece35081b107ea0eca350c087084a108c9a986ef2072148c2b581ff14d6274c4bb8a9d0a12406c371830b0e0e07ac53c8a31017e0b041d5835110ba21441668617a06e286a03bc2a5007a021c0d880770c2e14543b686a103fe147c2b587448d4306c423e8475178a147c3c190390ad61a823c1c78314ae2714529869320b11e0e1fa86930f0610a44e6862915211e0e8ba8a688edb06c49a9851f0e8a1b1c36187208e8b298454c842914e1185e04387cb036210948f389fd0b3e0eb453987090c2e4d4c81b872110a62a0450a86f115060afc1818a6503da10a4528852512de02fc7e54617810e07d48f38445888a2a042b5c29317cd11164e588df0c462a0a1d9c51f14ad01de009847500ed0a4e33786e884b31084962425793fe10a44fd41bb936610a44d641ab861a1094360909103d2253c4298938818f109445b403d810e1f241e9801308ea266c65181c5018e00f4519873d0da601da0b3c47d268900f6063808707a61f2439583510356111401e8303014e287201ec08704b21784160832b07a607142b589b9075e328c01e937d0b2e29ec06181bb13de0a4c198886b10c2059c1f1909d09a106ee23e8227044500f612c85e1037626e41d783d31946109423a824312ae00f44f78281076621b4421825703ce07b430b90c684b317840dd89b9075e07141e98ca308ea1a0c3498699218e090c0f68957007a27bc14083b3107e096201ec2ab00aa00f20d5c3510e560b041e980870f9217840e2856b018e26e41d78ca3061a063c05e81ab10c211860b386930d32431c0f6824282cf079c04384250c2e431c0f6824326fa15fc0b38461066115ae0438ca3084a1c1c38490c714f61a4c30b859705ea1ed20d5c0870f92031c4dc8351075e21ac80a40c7810e07142f083d319460f448dd859b24d61a64863824307a2166c04387c9222a28cc8dd869917aa167c9358c2d14f606ac06380870f9207b41a882c112f20c3405f8744854b049c00a856b0eda40dc152476d8ad60d9c04387c907a610942118ca30bc2071446f90c70e0e139428b84ff203625e453d8a33061a065405f82c10756038440a886710ba2e140f689b904861a648dd474590c221ac80b46c787a24e7a2b5c127010e0f4c00a80b7016240dc2f0842101f6148471c44b388522a021faca93085229aa1ccd1e7149629243de8a3e8417265452241b1836240dc0d8820b024e0e0e00a80b7054b147405742058d8e46920facaa70f962a220d8c20b040a07d4043842107ea06c41528ca3155601641c1871d152a19744f7904112ad0e0e25985e0854b0fd41058383036228cc1cc8015024e11ec091808708420a947de89b9021232ac8d286f9096506c60d883f5010e1f241cc820b024e08140fa8ca30bc2237c863861f152e1c7438b43f587320054105812708f60e0c091820503ea021c2128421148e0fd46518a491832016446f87450e9a1f1c8638a3f0faa26a41e8859b0f661b0c302918a87eb081452381b18416049c00a81b10f050e6610280870732291c52587bb14920fd42b582050732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb2c8fb415f8262010403b801502be059416581b903ee05ce292817283730c8c8438a5f0566251415984210026454a0dbc04b08bd0596098832302ca01dc81b8a2082bf04c4191844702be05942b580890e1604c40208077036211f423d874514421bc4167864c82cb04c4020857708fa0f148439101081d057e098804100ee2dac16584470ad606c4378874514be078a098c077007a292c0988a450ad6237c5208a430c4200f40988a4502ca057c00a8a3902e7146405a4131807a291c043804100ee292c0af8a0d0dca328c18487c7147e05cc8138a2306ae06dc0988dea836f141c2ef8a3d0a9e144c51d82cd260622e442c4173807a021c52387c7147e057c50683090dca0afc03b8a4b0afe165c2cd8a3d1352030c0b98a2306ae06dc6f581c7120206e20e3c03d148e0c2440288be8373144c51d41b7807a291c15f830902e6288c0618703010e06dc46288650d42189411741b7818606c422584f682e7030c01e8a470e06021c651807714961094211873d2036485436986930486431c1dc81ed05c6230c30f890114821bec51d416f88de3ca47e98e1e82bf40dc01e808700ee292c6518a4711be431c8c581db0c4e4482098c8df076501060209037007a01040988a4502ca061c0af41658ad629040d8851d147610a42928a3882bf2834522856b148206c44b3815f147610a451c850d21e228f20afc56b14821bc428c8721147218bc4e14131808204c40e08515002a071c0584131808201dc23d842308ea04c417b82ef078a0f0c1df832707de2a3c51b89bd0b521bcc27e8a2114fe0d5c963413182620104191840d02be0594098907482cb0104098847d044606bc5b7415f82620104191840d08fa057c111837d08fa47f491f415f82620104191840d0722308491f4131826201dc73c8aa907e601041918013002a057c5c487b502ca097c80f416588f611d40b9939082bf11f4696828f044a04c604380771cf22aa41ff81b108f61084009801511e6409c90a82651b7a05bc69691a7023e0a9c15081b90096392c09887510e9e36e42268f7e826314bc04e874d0892115c6d34041810e04c402081b702be1f1c03b8165164106de15981c9181906d60da898306b627720dac36d06b22622020c131010e057c3e38077007a10942108ca3149628fc02091b10d8e1a4c35486c3218e18148c34041807a057c04387c7147e010403b803d036a292a098c08702be1f1c03b803d036e292c51f8131036b174c8134131810e057c3e3803d036e28fc09881b5128504c601e81b7010e057c3e38a3f0083061c02081bf1285010601e89a914461cac04387c7147e262c60c8041021221ac437882b0262156451d8569076a0b0403b803d1496021c65180bd08c22f020dbc08702be1f1c0c3807708f6004c00a829d024e05949098c0d26ce0f1434881b31fa2278c4d8811f12de0db40f58a2b05821cac1da8b850b4221ac2bf8bc11b0e49ac34c8a8303da27f20b2c0870f8e0a74093818708f600540db81c9038e047c4aa893712b624cc0b281eb1281059605e83c512aa0b04395835b076a01040b2886b0afe2f046c3926b0d32253c0f6893c853b0a740e081c912690a760098015132606f49b341eb853a23ca0d7c3bf062e0de4206415f80ee00f423e8a47155a0f140af8317035e30848fe840c835f00f45238087071a07ac606415f807a291c0af82a5071a00f491f8a4682bf287401e8a4702be0dac173415f807a291c50e81eb02be06bc39d897885cf266c152c1bd12ad06be0438c0d151600f45238077155a0f140c38321035e06e420689b91336155c14e8a33076a042485a429d88fa0a720afc087007a291c03b8aad03d630341e2847d10a2219c0af8979064206bc0dc840d1372266c5c28a33053b1cf41bd86d3043d057e03b8aad02be02f405f89b90b3e29ea0afc03d148e28740c38957037a0f244cd4077807a021c3c780772426493c15287bb148e0a740af81eb8392255a0afc0870f760e340af83bf002a1044209837d1975057e04387bb143a1c94382847d08f6005451983b7071a104476f83911336048c0af89d5063e15dc112415f89ce0d5c372830503d628140f482e708260f0c4dc804102be21aa173c2bf05ce0c844bc938510a217f41cc885c83d70c141ab82bf078247ac2bb8a9f064207ac4bc938510a2219c42e8041073302fc4dc8a7b0b32061214ec077007a021c15287bb148e1e3c927921308fa0c5c14e8577059e08921c6c2b312ad0b3e18b83bf06f2103a14ec317010e1eec23e8187036e071c0e089b912f2266c05e82cf14660efc1bc829d08190b3e392835b008204240b2886f0b1a20ac53d81310ab213fc53642a5810e01dc3c79213007a005452482cf0dfa148415281c101610a9604380770f1e493c909803d14920a942bd838d073241fa2bdc08700ee1e3c927803d14920a9418b857724261bf4167847b08de004c23a857b0bbe141c2d683c308260acc03946fd859e29bc01e8a49054a0c5c04380770f1e493c04492130362004c00a8dd708522a5c37e832724fa11140e38035081e0bfc365c3790d95111600a80b0859f01dc01e8a49010e1e3c92782cf07330acc4ac42cf8f1e021c03b924f011200f452482a50dfe0c9c9098317059e104a193c47d08f60be41df864c859f07244ac42a580ee2aac043878f084a) (ReplayFast.packedGroup 6 0x13c28d89468d8f2a543138a908d7b272c3118a808d531fc43748a408d4715fc2c284bd13911a8650391eb15411a7e779860d1e0917f622685fc8d3b275430f89cc8c9b15fc2c284bd1291187623e846f0cee077433e4617803a37ba2fec4491afd16861c885a086d70dac4ab45a188fa11bc33e82d6864f0c9c4eb459f952e285c1b08a408b37162449b459988fa004c23a80150d462d6c34f436b80920daa2cbc42508460b147d5457b93be0d844ed45778e161c343fc4569954a29e460a89768ab32a9454e861f152514e6212861889ef163447444f5884a3eba024c95500922562279c0bf102a2074809891109e61af41e444e785d64c22264c30925ee4c3225ec42301a613f2230c42508421b5c36c86e10c0a2a521e4c3150e310e9618a830d148d013637286d91439012602087b9002600541d2878f0792013402481870bba1fec28c850d26ce251c4a4858508c101ce0f7807288c3154c18288d70b890126026804907920e943c7804108f611bc0098475002a11843fd9367076a14642868573128e25242d185530b0a3b32230c04d009224cc210845f005e01043dc87ef0a0e255c4a483c18db23052026c3a5084a214c044804c864b2df4039404d8f1e11f4210801308ea253c4a2902b009a0f0423083250d4a24f434481b709673d5c2278f6088c3253c3c78421084624dc3b48c89129210f42c68f5308aa3dd21e0c70b07810f26020842510a61fc423083c888d723842fa8a550c562a7a230c0410fea1fc418f83a50e4a1ee421288530112084c2108013002a117c024802f129e255c9b38933062a164c482890f2106201c01f83f3126e24f41e18761129216145ab9371030e065c4a0840b06fa24d21f9c68925150e9602083a50082109442983f312b61f643ef83b5079201262108048876b004c00a83b48093012422f43f392b6010421087d90fbe0fcc22f8049005e004c00a895712864d9c499830f0b26243c218c80701bd0fce02087d9084a214c1e4c94f128a0f063128956876b250c9b3819b12650ece523833114650e963f0895a86631cac1d5835106610e8601e842301a613f42e89436807b00f40208a4880ef010403b8aae873311f4237842508421bbc0ec867d0c090dfe1d289ec842740ac109837e872f11f4862437f86fe255c1b5d02b00260daa1bfc959008225541bdc713084a1aac30a838a86d74534027435b8b0e29fa1acc36106a2282a19dc3ab06a20f92193c9c106c2270a0f5c53f03d50c861e28326860b1ef459d42f3972a391a173c3c516a109861308b3084d30acc13442e3891a42fa152c27106750a863108cc0851f0c549c3426586ca2f6201fc7bd007d097e1ce911084b706a45aa4243864610c211cc7ed1bf90836016820c84031bb410041ff878a0e82020c743008107de029846a83db11c444e41eb8d9e48f20e8c70f0c3900360c3800c838f127429c41b788aa218a0c4c2f320cd057e20d911a827304e40e84131884a214a084c959008304c4043815f0212303402082b3036d01060c4808702be042460692130262010423e8411038e0dfc90a8222838f021c0af8109036f004c00a89570f8e4d9a0c4c131010e057c0849213078a3034020801505524a4c6108cbb210d04260e38521031204c40208077002a06dc0fb841102120b3c1be80ae821301dc020813103d606dc4be818903ee3b7c208815d25260dec56c899f021228da0dbc1eb02ba071c0c48131008206dc20881ed252608e41bd8ad912662504084893483db0104098818903da48ca0dbca5f0842004c0db41eb838e062409880410842004c0f581ff14be06dc1cb841103da0df45ba41ff83d6071c0c48131008201dc0d889bd03ee104400e817f0efe177a0f5c1890262010403b81b1002a07ac4de83c303ee104c00e81ff062e02ba0ffc07702620104209831f13b20ba40af8aad08fa11bc949867f20ae189c55141f78566256a0f5c189026201040f581ed16e906de15981b68313071c098804100ee004c55483c50a0e07dc3818a79048609f40ff8a1b059e49f45188999072e0b042908977062a02fc08489b7178a1a0c819826f055a280c4e981e904b504260c481090c2507fe0e381ff0a4225da0ffc1f7038e021c03b8aa90a0e29e4121870d036209f43cb813100820f1412f840f1ca60d2436c8703084a108405f873b10a2216480988b90a2629ac2588901099215fc3a384bd03fe1b0c3028a9284bf057c9118130848704c403b815f15520f140209223082507de098807702be2aa41e2804103ee104c174831f084a2efc30c8a9e83ef057c4ab81f7026208fe23e823e83ef057c09881f70536255a0fbc15f026201dc55483c50082104c212869d153e0c7c5df41c782be071c0fb8aa4847f0a9c10f41f7838e295c0fb863113a507de098804100ee2aa41e2803d14ae08fc0fb840f08fa13d4880423f826201dc55483c5008200f420981f78c623f520e3c15f0262010403b8087084a071c52f8853155a375c3128aa2838f057c0e388df03ee27544e28625139d07de46f912911be18c43148a9e83db11f4369873d044608e461241c782be01dc0438aad1bae18c44ec4165929a2514214894682bf04c4818815f02ca295c0208131064601dc5548431078a103c0e3823f26a64d1a0e3c3f5036106e62598a6482cb149428c815f0c2e)) (q (ReplayFast.packedGroup 6 0x24f48098947271a06ac4a489330a1e246a14ac12312aa0124237805f00c20bf43e9895b009e250c1ce849112ae1ee4338801500264d9c37c80a7015a1e2c49989470e460e249c441238092048c14a86ed066a021c3f18954852b00540099367009e250c13e804912ae1f340438295127e0b1437c91a50ffe0e5c1bd4295809e250c4ab830f0f9a01249868911207a3ed4473893712822d0449a819906be0fa209ec75f0445048e4aa8295010e04f40918049084a1f8c3e985550992214c2b3864c8d0302a432ad30d0e321b74508464d809e012423d842308ea09145a081d30b5202a4644895712b624dc4a384f712910916009801526ce255c4ad8941048a24fc47b930c8acf076c4ab894d0c3e253a27bc30f1179132609e842100263ce21c4c3b1120a420c1228798852b013c1c48943052a252a1dad27114890e2602486ed06690bf61ce9052827b04f417e8335881e252a17ec08705fa01244aa87e312ad0bf609e8123009e012423e871305fa021c1da8cb9234a1ffc1c4815b09ee132408389e3147e2a3c33883b10ebe1e2c5158723044a0cd48f5886b150641c4997861f142a077454044c9827a0bf404383b51972012427b893b0246056c083813d05fa021c1da8cb9009e1c4c02491a50ffe132423d86710ebe1e2c9da87230ace21a44a083ab0669159e1878925120e410c2b38a3707621e642bf8585097a28a22b3c881124a0eac1f3834b0ace09149b84567944202b453844c980924694043804f08f6292c264815b020e13dc4ef86710ebe1e2c9da8a230e460edc19a8869124a4dc42bf84bd038113de6ec8c711bb63564114865489930124212842318e21d9a17ec713009e01241e584f7234a1f3417e43b58246013c1da80a9014e252c4a187b900920c3c0c98947127e410c49b86dd120e2d04814874b128104f602486ed027a255c4a58087009e1f344a1413d827a012437c893e827b012437689570f721b5c2644123802a04f48e18567009e04f41da81d51972012423d8475234a252c49a895b0246091486b8cbe82471094211876702461b522b3c94b027a0054058808700921bdc2074555809e250a27bc04f00920f2c8d2808915110bf60448a44827b04f40278013002a250c49a936703320bf46328cb885fb0054009936705fa103c043804f128624d40cc804908f6109421184750ece469486b895b048a03dc65f440f809e250c02487c512aa0efe362895a85fb013c4a180490ee61bb404382958f9a255a09ec04f009211ec0098015027a041c9e891ad128624d49b38199052a24fc181835f05ce1b5c37b8cdb128d0b9e00a801326ce012423d8425084611d48d286d512b6435c1228d92852b00540099367009211ec212842308ea02ac37c8947234a1b542aa895b21ae091469e426d803a384209ec0f70279070651e8585149504fe17e89d8827b213c49a404f8382012413683bf062e013c14a840c809f070402483bf062e0b9c4ad826d027e251c055804f027a24d4237805f08f6108c23a82f707862b4c92c81cd126e13f42b384f712910efe09e82af009d09b61368048855f0054831404f809204fc4a386f7027a24d40e0846f00be11f47f284250846104409182a90daa0b9402742a985da0be420541c180920a540e0412388f6005439b87650246213a0e0c27d00921e5c32686f7234a256c0e08955055e0aa404387c10d02255a0e0c1c112950e3e9228a88871b1bb48d241c1838204f402482a9055e19342b38717071e216a0e0c1b1027e004c535851320e6412452b413d8092004c1ca81c10d4609f41df8797027a08e488c838d157a103c18f86d2827b04f44a543bf827a0efc02446a3827a0704024839508220efe3f6894a871b0e5423e847b08de109423a82f9077e0f0c49093b4827b1b3c02481c10c9a0e54351857102b60a541ca847b010e104409e87c106460e3455246d3809640aa367c049072a04fc4ad87d70e622c5c4a346a38382255402487eb1d69193609f8946838307044aa429d8dee46920e0c1a9038201241ca8127027e11ec23a87eb128e0a7449b8b17015a15c439b8731127e414c4a0895b0b5224ec2c483531b250e2e2128423228617a438781ff0dea40720ffc4250b32185209fc13f00920e2c0ff864d12a91a4e37689568c9b0124398870d03fa109421180890d261b544a786ed12450e2e4ad895500921094210838b0b371bd45c0438b897e0e2c2cd894b036204fc0fe8421002645740b2456b836215ac28f81648b37021c02487c10402255a1c5c049052b1fac4aa42458c9a166a09fc939027e255402482af0fd61ad209fc939009211f4212813f10a61fac7f29054827f24e42cc813f048a0c7c024847d0fae3fd2122c47d084a11d4157829504890dae554868915390bf635185891341084e17e82f11ab1042650e8b6112f1013e177840a8093012449c8955009240ac009804b009e1484292810904261fec46f838a84270124009902b0096013c28780f1020a0404292852112b204243dc895504261f8401a804d0d9e0dac23d84750b460c4c38c8905120e219c47e86fd0da6284c1828a208dfb11ec23a85a314e62a3c49489b107862424205810706924a0c52e8a2b022a264a369cb791d0e1b4c5148991077e0df487146d3a0264e3418289bd146e267c08a89088d9f0124009902b0096) (q (ReplayFast.packedGroup 6 0x1094210842307d6220c8279043149a1bdc10082dd0e2235643b384d10562181416042dd90fe420c441904f14b2293c2c286bb0e3108061cb8200847f28e41a78a610f8a0ec41a680870fc6296c16e836506c224ac4f08a0f207a075c11f89c506160faa1a7c089069d06b652b8089018e05940d181ad069f1f641c6803c835b05940638a57034628e45288a590f9a0c3c04387d314b60a7c1a78593122240f41af81ad135649a41b080ab141d06b60b28a51018e28e452b81a314b21f3404387d314b60a7c1a7830f0b260d7c48788db120e23f436c8931009211ec2378417002600540d680a90af22ad42ab83670eb617242e28eb90e4e1ca424a91f927990d7e0098015033202a455a434f94b2296c51c830f14a21f3452685532086243c46d834f032626ac1d08526869f294421185c50afe4c1214fc5311472294452c87cd010e1f4c52d842508460a7c1b08351141e289437f901a853f294452c8a390f9a021c3e98a5b12d2066c024926718e60a7a0d1c08914722944212842114c21f141d88087071229643fd830f069e0d7c4b4853103361bdc1f388830346413c6ac83c90db61814529435f94a229843e28087009211ec2128423002611d400a835f149a02a42828ab50b46293c0cc858516ee364c4d58767035a32fa1afc30f07621f14009801520862da44828911156a40f4936819313562d043978a24869f2944530838914b20c3c3e2808908f6108c23a8201072e2934821890520260d3c0538a0f069628945a085a91356246c2028a4e869f0d2423d846f0026005455a857506be0d8c1a78a0f13c2289437c86710ebd0e5e0098015015202ac55a835f141d080621284230026005429886f703461b5439b8a2506960d3c10043898f8a021c3f18a5b069a0d941b0835113c2283c51281d7138a0a0c10c89f8869b1f1404387e314b60b74495903d124a23f43928fc3149a0e24937819b06990e26186834d8a3a25a216ed37b007e15fc2c289ab097a293a11fc013002a06640cd8ab5014e25a2100ca0f015a2ad2063c1650092031c0658201078a1f5c7e88a570112469437b86ed0a610806063816514a2298452b87eb010e1f041008a588197012414d80ca818f296c02080c70fc2295a065c23f0091031e52d804102ca031c4e281ab019629520d5c1ab14b6010416e8a6114a2293c2c28a5b0e4a01043dc8a590fee0c4c8f5859313f224141dd90688357296c530872500821ee452881ab14aa0b7452c87f7062647ac2c989f9120a0eec8418799007e15fc25e89aa85bb1fc40ff41ab94b60104065cd110fe2295a063ca5b14c21c9402087b902ca29440fe831f14ae02243f880c714b21b640d580cb120a420c1f9803f13f21d844d540cba61a0f245078969019600d20d5ca590db201043dc8a4f0356249c82788c10b264c341e482dd141e25a496480ab149906ae39280410f7201241f981ab053f27e403589aa82cb059452b42398f2e09f420941ab877a16349bc41658712271414f8a59062605943dc87f50fd21f7c51c8a5b14c20ec436c8719122240f48fa8a53047206aa0b2c389053e29640208a5b02ca0b0652c89c50c5a294a14fc9c500920224212842300261c2c3f785230a1201044b48051149e296c18880bf0e121bb48d286d514c21c8c39b8a2505820edc1cb8a39069a0a7c15589f913c207a4a058fc0869b010452d870b0112109421186ed0daa1cdc51286b70ce21df44f08285069a13421cbc04908de0acc0e48411011a0e541c9806487130e2452c87ef2206010452d438983fa031c389837b0082296c0b288e086f707f4063804908461ee43fa87e90fbe174451c8a5b14c20c3c36c87250e322414841937b07e627e403589ab0b1a293c28584ff09fa25a452680bb031e49ca11cc16514b601043fa8a39050627e48f58f2083570f941b2836113c2077450741658092022423787e90dea19ac04391a514c21f0c51c82b3039208e415b8fd30821013e1738a6c809325540d5804f06f605944a389550112012437b91a50aaa06ac55f808686f714542b542e794b210a454a4165897e06ac0d882e7009e0dec291838902c90dee173804f06f614241cb8389097e15540d581b1010e25343a284290f8629621cbc1ab009e0124211873120d90e262aa81ab010e23fc4aa80490dea0efa1bdc2e7097e25540d5804f0ad614b219ac969085225c2173c04f0a3e1484024833505ce1bd44a642e78aaa25540d580870092109421082e70f862e0454a42e792aa022402491a505ce2a6219ac4250842004c22f804b10a645244a742fd948e462c520862d045d0b9e4aa8049052b10945db41ab809e01243f4895480bf0b1437c86d4809f013c4a18013002a4d9c02f8049081e1f34349405f80be01241738571128e109421180870ee21d940d5893f06060a541a58941058e2d0480d86d5126e256c388870b129222f44ab42958092017c3b287710ef20a52173c05f009211ec23789350aea1bdc19a80870ef21d940d5893f06be0a56173808912a909161ae89dc8357012402f87650ee2109421182c50daa06ac26f92d6835711ec23780a71fdd048e5368a690c3e299a02fc04908de048c030805f073a013c23d8423002611d400a894326ce2554338849105fa255c3dc87d30e060a5449f8245057e4c3439b8b410432241487d89370b52) (ReplayFast.packedGroup 6 0x13602682e7818e004c80c9048809b062c0ed80c7053a062c0e282e703b210944298089009a50b4024904900861ee423e847b084a108c00a80b5015e1bec10a86d50e820abc89b93f5113e381c181d16f220a287c1b28a0c855f0abc1be832108150b9e0c58421084a400c38e80c700920054728904885bb11f47fd42d785f20bbc6ac42af809206f415742cf85de0c82165c71d03bd0b064e38a3b050627ea14ec0c7052b013c55242598026005436581de838b062c0268049084a108404380770dea096467b81bb039208e414a82ad063e071420882f90efa181214ac04d010e096467b81bb009207240c580770dea109421086050cea077c167932884730b94177823884b3062c0268077047f1bd414a41bb871e2aa20d6c3b50ffe021a0ccc19b01bd064e0de840a8317031c0b8c4250e2a238423585f510a618ac4ea416582ca2a3c1ad89bc82cb05944d88585135d05962c4858d14e502ae19a896a81530964063405f884a108c02f404d809a2a9402680c7009f10943188625009e274a053c2cb06d215ea027c853153901360638089009a1f84020804f11be0cec55086251555013e02687e10082031c0278aab0c562a5a027c049009a1a4423e9275043d013604480c7009a1f7c01e829d06760b04027404d86be0594026836106a2029c50e82dd1465029e063816506be01341b0835106ca08fc0448363010e1f4c21280a706b2276c10c89f305060c9c42982d6814f031c160870d0b2e1cf40ee89dc809b0594063808906be0d8c053804d015202ac1878171208a28520b8c35f018e059405380a901560c3c0448363035a243c46d8171130e06642ab84550b9105c6063808906be0d8c0b280a7015202ac18781ad120e40a402682cc815711ec237808906c6021c3e985791516266c50e81990aae0c0c055818b07ce26e41d683a1140a29ec8f58a9f087a05c479440ab910641c45b340a982ca029c063808906be0d8c21284230156064c5458a1d037628cc80d86fb152a02a41af83ad140a05be10c81e481530c0c0548ab912f240a4440816e83770eac5b39029110205bc054897883270594053804d018e02241af8363061e1c640558165014e031c044835f06c610942118907122240a481e838d0df6406c5b38a15141602a41d5816f12c902ae0b280a7009a031c044835f06c6021c3e98425084602ac21481930e0206e41738be12036154c0d6831b0711064e1af8165014e0134063808906c6064c48e9071209e06ec18182cc8377285450e830f0359064e063808906be0d8c0b280a70156237c0c980870fa601343ae938f0cae06ec50e82d78c4a28620ddc46f08f615cc5b39029120e031c024844b08b23ca46d3930d0a6228cc021838505ad064e2a9834d151502ae0638a6d11be189453440a782ca031c044835f06c6029c05580ad037206ec536830f0db21c64482891110ce40f419883890e7a064a0ddc0c705ce1b741878719120a241c488886711fa40f41988fc307121c8c0c9c381068e06ec0c992688713289c2148a2c82df0e945b140ab814e0594063808906be0d8c0b78a8b13360b7451982e7152a06642ab83ab14da1b849c780ab123e25e481e83a507cd05be06382c1014f0594063808906be0d8c04387d30e1a11ec23788df0b2e1c8c3d0873d014e15e40b7830f0db20e241a681ad120e23f47e1875b0aae02ac4c74389871228ac4b7899307562dca1c4c6d9061e06b448388fd0eb6155c4c4895d0756066c932416f9516266c51981990aae0eac0b78979074a0e5a0b7ca9f0846322453d843d02dd029e063808906be0d8c38685970e7a05941c480a714660eac5458979074a066c1cbc3e710fe219c1d943898e1a165c39180c701120d8c18786d90e32241c47e87590cae1c720b2c0c701120d7c1b180870fa60594555435f86be031a11fc0c7047e0d7e52388df0c4a290a11fc0c706be08fc0cd838912f2237c54f80c700924124021862913a90e26063808906c6021c1cb8388876f01440fd91cc872f031c2128421071a400c356844b08aa3bca1c6c0c7058318c41604389818e02241b1823f0326021c3e988df0a4e0e8431289b486c717848d2829d0dea163c2148a650f9a29b211fc0c7047e0d7e54588df069b1894541433b8dea469211fc089047e17843e691a50dee1bd4027423f810e1f4c11f830f074a0c0c5558979143a0b74519872b06a20fa444088fd1f8602ac53642dd8e1a1094211873d2036165c37f804e847f021c3e9823f07d23ed41f58349075a0eac16e8a07134627d41b3873d068e261216ec0c7010e1f4c11f83e907d60eb41d582dd035a243c46d8fb5009242a419d87b700d6269a19dc57f08aa171a16ed16f140a0864519423f847e031a160c8df08d508fe441904f035a237c54f80490c52112c22a89d505623bca0d6c0870fa6164c0b2c62511be2a82063c16514a2031c51c8a57035a08fc52c87cd061e021c10087d314b60b0416e8883209e164a16ec013002a0cec1f48fb5144a0d241b389ab0e7a0d1c55a42c194b628e452c830f0f9a012423e8013002a06640c98ab51356164c488903d0676289439e8347070a363a100ca3914a208fc52c87cd010e0c3c00980150ff608040cc819303362ad44d58969014e2d045078681144a4144473420194c20ec45288a590f9a021c18780890092)))) (q (q (ReplayFast.packedGroup 6 0x11bc21284210cfa400a191c03503ea02a428d8087040a010413c87f708fa1094211801506461bec80d80af03ba088a191c0a9035a09e628c8034840b00d404382051556090e28c80a8840b021c0fa80350e260134102825b13ae090c13c82ad8c5a2a5a13cc04904b60acc23d846f084a108423a90030cde1bec22f82cf0a02207c9a381df015a1034205899d00ca1f840d991270b4605944744243806a11ec0fa808708de15e40568713009a081412d89d7084a108426e862d152e181433781de840b021c55341f5806a1454289804c8387012400a81f505b903b680d822480ef14ac9f084bc806b01dc02482432016012423e9217006a070c03b83c500260054846840b05d20c7c102403588fa005415680ed006a09e405b4243810e0afc0e1824285ef0124210834c838701240de8015038602c215fc04908fa11bc15982a70cf9090e03b8243009a096c03b8243010e0afc3f088df0082275c555862715410afe03b8243078a021c23e846f0cee19f485d8425002a450c30c82e90816168405b4077810e012403b82bf0fe61fd4026914503fe450a16ec015016a0ab42b742bf8152012421082bf05af011422f42bf809200540fa8087057e012403b87f7056611ec2118475002a02d405882ad062e2bc420585a905ee43a215fc087002a082e05a80770fe21c2c024847d08f6005416286f3228e1d041bc80b1037a082a156c015219d082e1918049002a1cb405a86f30c3a25fc190840b055a0a9c0f041f5837a02c20d6c4250ab2214c2f4413d884a108460e40cb808e0ab410b40878092108400a80a903ea04f406581ad010e0f2c28c845f206e44920d6c0cb027a07d40548329035a34fc151820b1ab214645ed429d858e1cdc148413f837604fc12bc6c70c5a188c54f41bb950243bc54540cb819606ec1ca8049037a0ab418f801d08220b5c20540cb83760e5402481bd019609f420882a904ae0b5c1ac8d5884af01240dd81bd072a032c13e82a9056e01540ef82dd00bd032e0dd8395009206f43cb80cb08220aa46ac801c837706ec105c2bf015106ee0548257067604f40fa81bb06b6021c193829d04150d6e385833b08f61dd43bb87e71ab21e5c9e88cb9001e0cd45de809c83770cec09e81f5035a06ec04387750eee0b5c1ac8d59055248d42a5899886b30b943cb827d08150d36042845e867702a4024842100fe117a194c0a904ae0afe60182a284af096c338866b03c104f605482bf0a3e04f412b87e904bf075c0ee85e884af02a428f813d0a2614840fa8049002a021c05881bf04be095c67b425ba28a012209ec015027a02a42908513016104f612d87e50fd20afc37c856d073611f409e82c508fa11bc33d81db0715096e15f856d009206fc1cd80a903ea11ec23a80870bbe1e2428f85070b5a096c67b866b228a0782183c62d15310b9e523828513a90afe0548521002a144c05a42a38842117a148c70b0dda451a12bc39325e9091681a8a23048a282a0fac04908fa07d43e99275043e19c482041f5815201248a281f504720cec2f44239802600541788089040b2d6c8a141f58dda1f4410241c5875e0eb44d141b792ce28344fb8a43147e26a415f8307213d02ae4bd836112c902a605480ab00fe01220ccc47b08ea1e842d140ab809a01240558041033201dc01e824305662a9a0ccc04d0dda066405580130e420144054419981560134063851d036e06640e286750ce20fd20e2c04900ee00f41538242833306dc026847d08de066437686ef0cfd06de055804d036e071401e86ed03310716026851d00821c2c0638425084608e436a86e90dda07d20dbc6c303330134194906b0157031c02694270e161094211801320921c6c36a8723015635640cc9019009a195c0639049005e1ee4024846f026207640ed804307324b643ec8cd7036e029c0dc8aaf154229244bd86892046281c03589ba837301240dc81c5144228644b28689204627cc03589a4838b1b945b392bf0eb106e650689670dca0c1c86840a7837229240538a0c837306e450f835d13e106e61b2857a8333031c02694270e1602ac6ac842508461c6c36a81c5009211f423d846f0cfe19dc02a87d90e820e141a28d2302b502ae026870b018e509c21284230e361b5482481c50092108400991850c0a0d3405587d90f3e1e8c1bf861500aa0adc1518291076d02ae1a68425009a031c38d84210c0a412401787b9038a012412b87ef0fe20d6415b86b100aa1a0c173804303ca02b40fa90c90e8a06e405583b124f62d740cc4359818e412402480130562406212bc34d084a0134063871b084218148c29049038a0124009859903fe0dfc0db805506d60adc15382a305221ff4028851704ad0d36063904900921094026871b084218148c2870b284e108c36a81c500261f8c3e887370b3207fc0db836b069a0adc80c82970be227fa1a6c04908fa3472193c657010e11ec3cb8239156232e49e88cad07c6262c094809d0a86321a14ec70b0dda109421186d50e6e1df45a68410838b07141c1804c838b031c21092c51806013438582c5084a108c37986d508fa11bc0c5832703b640dc3b1867e8317004c07d81d700a1013621284210316071414e83310b36013219acb8701390cc602482ab05621ab416541418282150a193c01320310c6e02480150bba1fec0e181bd015d) (ReplayFast.packedGroup 6 0xd403b8047015101de15180a8809b0a5c63b40418926439c01ecf37088500d6020804d00ee031c01a851f0bd100d60438035007a01342bb8041084a20043fe871b0116186430a82f10f3e451a045ca9322e62a7203bc44701510136026824300ee022c00a914e8117021c23e847b006a01341a780890e1600f405484210e36451c3a087ef0a1a117c23785730f7202ec0458109151e2a3453989291361022e0438035007a1094026834f0fde01dc23d846f0ae61084054845f08ea14342d1847d01121c2c38d91470e8202ec04580e30c2a1aac30c81e7251e059405e80ab0f7229c44e38a3b14c60b044fd8705061602fc66c84148213021c01a803d084a01341a787ef00ee11ec2378573084202a422f84750a1a168c23e80890e161c6c8a387410176022c07186150d561a0c9478165017a1c8c01780ab0f7204243ca8a4b155e2764504855305063c22084c9271032037a071c9b515422a8c5348b7b1505022e04380a9084201342868035007a1fbc1a7847b08de15cc22f847d01121c2c38d91470e8202ec0b28015002601dc06c80d7017a1c8c017871f015601043dc8607011619fc10c81fb06020ea406f88152106404c3cc8a7114fe2a3c9c689bc8117012421080870152117c05e801500260134286807701b200d401e87ef08f611bc2b9834f08ea11f4044870b0e36451c3a080bb01ae0594084808b0c0e1c7c07186b08213181c0438035007a01343f7847b069e11d4054850d0b461c7c385808908fa3aec3068ed501c747c435240bb8082021c024847d08de069c05d40bd810e11f423d8035009a0d3c044870b007a02a4210871b228e1d043f7845f08de15cc03b80410092061c0c880bb822a020403c801d02b60e1433f40ab84b602a204cca990c422a8a03bc087006a00f402687ef069e01043dc80a90a4a143428c897b12de25f44b8896d12d61b8c2a983050e4a245c2f88756809b01040248421009a096c22f8045017a00d402082fd009a096c0558035010e00f43fd88df008201dc0cd86bd150501de03b804d008202642808122813300d41d2804d0842117c0178049008a02ec043803d0ff6038c08f8099121e29cc4038b5681c701040844099810e00d401e87b9023e0264487834906a20d9c4038b57251a28a44c889af0e7a0d1a05dc041010e02ea03bc04d0092108422f8045006a021c01e87fb097e01dc01780410f72038c0c88431121e4e24084c25713a9038e02680490842117c0228041017902ae02680490842117c022825b008202ac05ec97912e218b44b040ab809a021c12d8041015602ee4eb82ad155502ae026851304b601040558a6714da18b44e340ab806a0e94024804d04b6108422f802f008a021c01e87df0a26141c05587b90176291c5568a7b01c61c941d88049084a2054841927b0d06185454f806b07e6281205dc04d04b6141c02080bb139218b453a40bb809a108422f86e3010e00d401e802f0f723052055c041015602ec01a83a5010e00f43dc80bd0212063c072881d122204fc5368aab155a24a453d413f810e00d401e87b92712047c5374109810e00d401e87b9147628f45248929149502ee4d989b90c5a2682055c087006a00f43dc896b12f2259c4be896d09ee257a020c087006a00f4024842108460104054813f0176022419880ab08be174402292d70ff61e943d093370d6102ee09f80a9010e00d401e8041009200544008521228a4a8423e846f0cfa0b2a055c0a90092368c0548447009206b4210845f008a096c0438035007a04fc020847b08de478c23e80ab0bfe19bc0dd81df017617743ef874107020d140ad40bb810e00d401e847d084a108c8df87fa815706b405480490842117c022802f010e00d401e8331027e01043dc84230d621c7415b8187037e069c3fd852b2152237c27e81b7038a02ec58980ab0caa042453640ab810e00d401e87b9121e2444403903d01ca02ac1f341bb810e00d401e80890bda108c353933725ae322c6508c850b5e393480641ad81520124210845f008a0104222413f810e00d409f834f0e1600f438d8089228e02a4024842108be14940208079009211ec0438035007a11bc8f18015035a06d603f8b24835b021c23e847b0c9d04fe0548525010e00d401e871b12fe0104237847d002a4a8433e40418842109480186fb097e17b40438035007a012421180a9228a144c28c87fb100208e4386901b0d4e19bc8a381df0f42221c0568040823f021c01a803d0f721b641e48719061e259a020c0870152111c01a83a308563fdc45684ab013a06d48258a34806b021c024847b08de1094210803503ea081402081ad05661fc43f0804d04b6146c09f86fb2006117c16785010cde077c18b80ad0af2047c9a3840a827f06b410280410fe2013412d8035027e02b40f1413f840a01040d687f1009a07d412d87e1037604fc1028041035a012415984250c2a1a9c00e41bb8376081402081ad0fe2013412d8dc0837707d41028041035a1fc43f08035009a146c210845f0a0211ec043846f0af2047c23a85a304b638cc7158de50b7e06ea08fc47b08ea168c01787b9009200540c381b3080202140b2811f11d226444cd895d062a13cc5ab41ad815209e40d6803503ea02a40248323037a021c102804104f21fdc1e28327054e0e4486c840b05d2415c8a1432788fa)) (q (ReplayFast.packedGroup 6 0x2643f887ef01d90266027842501c6214c0fe846b047e038c027808714b200d40d8837b010e296407181fd084a214c23581d903b6283c18489e114b60da40218a610dbe2942021c087009e1094071885300920ac40fe803503621ee43f087d90fbe1f4c51c846b14b20a7c52d830f03b2010c80086d913c2076c0f78365141e27e41668281102d021e027842501c6214c0fe8099006a06c4024842108464b142278043010e1f843ec87df0fa611ac29881d90df6076c80d80a7073e3c62043c035009e012407182b1084202642278cff084a214c04481b108fa11ec23a80870fc61fbc38d91470e8203c408480590d621a940b781d7277600d423d846f08423c649758bff13e21d547a8410981e200d40d8804f010e1f8c23e84210132113c3f892c501c611bc33f818b006a108467f842510a607f408482f31e3104262cf8621154228641b0822e81e300d40d8804f010e1f8c04484210132113c67f871b228e1fc407181d903b6029c19e8f18810f108401a8099089e33fc027842501c6214c0fe8089036211ac0438d590279021e21080e303fa1094429846b258a026422780350362076c18d82151d52013c21280e310a610840fe846b03b2455401a8099089e33fc02492c500864b0c158808903621ee423e847b002a02bc05a8127097e137c80184e51ea2195c35391470b7e021c391874127820abc18188ab0372158a071c4210026038c084804f006a06c43dc89c514b234443168a5514a647ac46f934f13f2298434186a7077604f438e8a5b141e49ec81d892681c7013c01a81b10fe20d3c3f780e301db068c10040e38842045204cc04f006a06c4210801301c63ba407680f111be02643f887ef0212068a04cc0ed0842004c084804f01e2237c8f580ed0132195c210803501c63ba44e28a5913f218b41418a53147204f419981aa81e303b4078912f084203b408ac0130213406496240f181da038c02780990cae1ac421080351dd2340c04481b108fa004c23a87f1069e1fbc0d186a5258a014438f80f123e103b6071804f0132195c35880ed084200d46818089036211f423d842508ea07f442981d908d61f8c3f8834f0d4a1c6c6bc9146813303b401a84211a063d3c02780890362012421280590d4e19bc6ac8f610c2a183452a8a9115424b140b8862f0dc21fc41a787ef139e290c04c8a83008625cc186819b110a0d840c58a1881db108401a80e31dd23d3c02781b1084a03b402c86a71ec218543068a5513ce04244e78631050a2a7c3f88a42821300d42108f4f084a06c402780ed00b21a9c30a8f610c1a295496192c51a0602246ac8aa113ce11bc23e867f0f7201240218109153e1fc41a78a431546076c1b287250371042601a84211e9e06c402780ed00b21a9c7b0860d084a18540248a55258a010c4b98d030112356455089e708de11f433f87b90db20f2448388fd006a06c46ac8aa10f72108c99b81db0e4628641b4875881db108401a80e31dd211bc212865701da0b2c374885322aa08a47088dc3013903b6210803501c63ba402786570d62340c7a780890362012423e847b084a11d40f081e503fa214c18c846b0fc61fc41a787ef0de6068c3529147258a4b0c0f7874100860f1c18080ed0c42279c32e8aa081db00d40d8804f0fde1fc41a781a30cae1ee42fa89e512e21aa421e8229204629d44d984fb0979038e01a804f03620124155833105620782063c73708cd02f60ac8cb2815727545028283148d013e52b804f052901de0a9808c809f038c0278a57006a06c4024847d08f6108400980150e161c6c38f85230a121f6c3f29147258a07fc2cc874100a2021c05581ef00d60f1c40d404f809e00d40d880c701c602f4084871b228e01dc3d183210ff901de212804f018e038c01a81b102121c6c8a380a90c2a295c043847d084601dc07680aa80ef109402780c701c602f401a81b102121c6c8a380a90c2a108452b8049022a1ff408f80770f19047e024829b0385045602780c708de038c05e80350362042438d91470842295c962847b23c6012423e84250846005480d87a1022a473429484bd024a119c0da41158842295c962801303de406203bd1d90c0a01da084c29514ad038e52b8035084233f42278d00818f1c445af40bd94ae02f48a382910dea05c205ec423006a06c421287671ab2295c027804908fa11ec21080150d861cdc3988765258a18142cc81ff00ee021c055806b024a436c11a81b481570dac5014087806a1084259407788424b1402480430115013e52b8035084201dc67e8087084a004c02780c701564b147548aa502021bc4028914710a602f454e90030c422a4a063c035084201dc67e8087084a004c28a851702e24b1402886fb200602f48a340ab806a108403b804f19fa021c0d88f4f154a1bc4281914703323d4c2dc8a8880ef0124212842100ee14749628043015602a430a866c8157021c01a842100ee4b140808ca90a3a02ac8a3407788424b142278076817b00d40d8847d08de1d8c33e81d90ced01de009805108de021c01a81b108fa10942108d0109ca451c03b90030ec646ca05dc015081642ec1c880ae80ef108401a8d01010e13948a3801300a202a427a80771526140c15040a9806a02a40d840ab8df605c2054c79f0b31021e01a842119fe295c2278d0280ef408453c40358092) (q (ReplayFast.packedGroup 6 0x4c00a821f068601ac06b8ae8809f008401a81b10fb211ec021851f08ea14342d185250a32012412d82c50e161bcc8a38421002a195c37481e1016201541a28b25034e059470a404d807e0b14010870b0de6451c39183d3008600d40d884250846147c28687fd033202a480d80430042146428f850d009a1c24212861508f611bc2b980350842013c7b48f571a1e3db427784f1010e16c47b04087950628ac308860b1861013e02180210a32147c286804d0e12109430a847b08de15cc292803508422a7430686090c1e33ec7a98f51009e28ac4b78a65075602fc88b404f806a10842d88f4e809b109430a847b08de15cc01a842114fa298c5398a770aa63d443068f68808b0134112403f8086008400a81728043010c043804f007e00d40d880990ff2141c210804508de11f4010867701121c3c9a7879f228e1b5c290845f005e1ee42b44099808a008401a81b1084a1a9c30a4087808a013c01f80350362200446f87fa808b013c01f8087008600d40d887b90092108454f8aa114861b6418780991506117c38c802f008a243c4b9880703364a345ab89b5074229da04cc087153e00fc521830f006a06c43dc804f15421b64021850714ee1c64483905b16ca144c53440898042195c01a842107e1013e01f8021010e029c0278a4301120b141638a19069628ba044c087009e02245418021006a06c43b7847b084211d46ac91a50e22435c5518a770b0a342a044c087009e00d40d887e91539013e01080350362084c29c403f804200d40d8803f0fd6084c027813120ae17a2027c035036200fc3f58087153900fe0108035036211f4237803f0fc219f433b804f03b2450a027c03f08de11f4010803503621f8433b861d078a1c3415f842500260054098861516b61e7c178914701e202bc02481bd0b42438c16e403f8086012421082d70042021c01a81b10f721094027861d0d4e1fd430a803f153e2a844b98a6915061b641e4905d01cd013e8fb803f8042021c021803503621ee4212842108be00bc28985010fee1a9c30a8a9f154225cc1e08a768043010c02484250842005422f8045009e00840ee900301690086021825b03c60224010870f007e47ac23e914b00bd00fe04380890086096c01a84210042117c0d884250c2a1aac01f80990156038c35040ab81560224021825b006a1084010845f0362109430a86ab007e1a0c46f91eb0f72118405b8927209e1c6418782fc816f00d40d887b9016e28244fb83b124f502de01a81b10f72032c392928a81570224021825b006a1084010845f0362109430a86ab007e47ac0554099809e010c02484210112008422f8045005e00540098b5b05ea0ba401a81b1084a1854355868311be47ac12d87b90fea02644ea8aab12f22a2c5568a0506221c94945892710324a344dc81b301750266021825b01322a5c31689d68133010c024842108be011401a81b104b61ee436c80990e320f2418989608133022401a81b10fea013c01091eb002a004c0218b5b010e0124210845f084a18543558045005e0ba417d868311be026418386be8133243c4038905210600d40d887b908461c9493d930f25160b6c17083bd0afe27f44b180e5134613f42c2819710be2d0a027c089004247ac021808704b6059c0278695137e18b44f2403f806a0124210803e804300d421080890092021c04c89e7055600847738ee9192a35ec01fc0791bdd00860438a9f016e2a8436c80890132010c12d89cf06261c0c01a8421088e06c43dc847b08de03b41e987f50fc22a0c551803f132e15e42ab8f511eb6341424984ab116222a485188950512110c38c81e90776008413a403f806a06c43f08aa30fea2a0c55086d9009202644f382ab0086096c4e783130f7210942108055037a09a438c8905210600fc4da83c310be0b748018e6681db021c05b8049011202644f382ab0086096c4e78a430506280407686990d6103b60438a4315422a7c021803503622a8c3fd83b10a4225cc076819506ce4992076c0430a4225cc02489e7006a10844cb8055037e01ac4da818f1bb902de04480870086096c4e7823f04ad0266021825b044e4192044c08901320b2c2f4409984b6010a044c25f006a06c43dc8aa5220a286a043c099006a10840768059010e02245df81d913d9026604480870c0e010c04c825b0cde44ca04cc089013207645df40af8086005405b851b015d03c623e846f0dee1bec33b40ed808601242128421002a195c044845f0e3a400c89240e393ae0a0c52440cb93b20a0c5254087810e0226303804304ae096c34e4087844e00d40d8847d08de02240fe80870196038c33e92d9066208c4173827f0fea2814a17847d08de089c33e803503621f8402192d90662077c18b829904b2102c17b916481c702240fe823f177d032e3138088814f00d40d887770842338c6728d588113089c021803503621ee40248421010e0264044825b047e0cc4353845f13ae275414c80450db225841e4890711fa195c113803503621ee4024842303be4cdc391875906920d941b689c31302395418b8192813300d40d8847d08de1094210842308ea2efc33e86f50eee076c04c92b90b3235643eb901b048a338a04cc03503621ddc109804300920a648af8d59058e0b940658244810f089c027c043009245141654043809e00d40d880870086) (ReplayFast.packedGroup 6 0x53600793df029903960298f26810f021c0728dde804f17ec013414da3e205320ccc45d004a138c80c909303b243f2013cc5d027d004e0098026832f004c26c4193802613aa068c01301a1064600983cc8317004c87240d5802603520bfc013176505ce00981f0818b004c062417180263a6a0b7c0131fb9059e00990bc82bf004c9f6413f8026448a098c0132161046e00987348233004c411410b8026120200bc013002d021e00981310946021c0728d43004a04fc08584830ca209dc42a912321ee4d0c08d410b802603940438d43026224644558821004a194413b885521ee005c9a1815d0656023c08c884f0216184a010c021248104c609880e51bd218ec0438d43027e124c20d844f0c1a246461c88ab116222a4004815f11ea22548f0868b236e094c2c58de519ba05fc309887d200a378a0b2c33704e608820a6c00f23da2fa209fc0e50262021c6a18ddd0cae300a09ecd951da5026e04d9336826303946f3808701ca350c6388125801e02860098025046e43fc40f90bc80c3004c89c8235169e018440f8473043e45b41e386c30d9a00a430280a08247067489f411f8d56366208ece0d24ad0456364916c82132ccc3a885bd26bd03c6670822281cb474c5c580e481cf14d42d8855e81cb03943cd80e70cae007407280871d523a347598d6b01e23fcc75640f1883603c43098fc525363abc74e85352522346447240f18c7621f447288d90f263a72073c0e51ffa0a9475e8ed90d62186c23140e5810e01e46b38d771ada03946ba8f2b1ad6039c6b88f83010e01e46b680e71ae22c046b4822924ae22ac84491ff01db17b485940e78836246431d88ab1152422443e88d90c264a6c6b440e5810e01e4628800f01c7004c87f9329194e01b40348bb3002e1cfc25d93368197192c60b40b189163cb2044c2492461021e044808701624a1400f8c391bd102c60449255016102de7db8513275102c60448087003e0b7c61c92851d6502260448dd9011202c404340af8a7a458a044c087011202bc05b849308a2032c6f38c6f18d6245464a88b1115222b48518803112a422c94b82070c2200e406c80bf09d241e4a1985ed1bb618dc114828f062a0a1c146922d1029032e0438089015e02dc2288915115a422c103803901b202ee91884e902aa213483c40b7816e00746ee40b7803e30e45c5801d1d65022604380af011237646f38915115622a48448de3168e000c05b89151bd231ac22884931152225494b88ad211622c48518c950e0e081c3088039017e44c46ed8229051a0a1c1d683db204902de20d863b252221f48fd8ddb0c264cfc6f24089810e0224058d24d17163a62044c087015e02245a380031716121c00f849308a2106c48a88ab1152422405b80bb016218ec43e92911876184c68693af1b2502c62438dc31d4a08a43aa86670bda02c205dc01f18723b4205bcc391db102c611a879d22d24ea2044c49301123a344528e9681132e2c044841b122a22ac45490890162000c00c8eb11d663d0c43e92910a66184c59e8e9c81630224228841b22fa24540fe88ab115242244458dc10bda10bc7588eb310fa4a44309929b1d39022624984511d5a0064044917c815f467404380af05be3a32057c087015e2d1c00c8ddc815f33447a28087003e02bc00c8c391d6502be16f8eb3101a3a32055c7550cc60f5444840a989c633c2053c0cf07be437a045cded00924d1a043cddf010e3aa40538ebd01160064993928527c5029e840808b8026021c7548457003232d4007808b091a093c0538e9b015222ac97884951d76314c0f68eb9019e3b02054c5330c8a4714093824f091a44f4445842f0bda19ec17186a70e8615947608eb90b7a157a053c08b010e3aa422b801927c64da404cc5ed194d022e043801d1d5102260fe920526d1021e6ef80871d1e3d14103845b1d7a121c6e188251d3e00cc2f68229095622ac45890892146198414386392545021e75f91d30ca5017e009911c809f04cc08e404d80fe01ba024c1f320ad011603d814c808717f477984571af900fe0098f06807b004c1e790e4806b0c3436088f88043120c25084d4802b124c01e8918802700d40d880430042005412d87e30fb2146402482930026077a00ac0150dae011432b897f007e2a4a024c01500922a5c3738a6e8093005437186e114cd011600a86d700421c2c0218035036210841f89147007e2a4c4bf87630a322a9c3718a6a807f005401080430dce14645354015804200d40d8803f002a1f9c3f18a44802b008402180350362005402280490fba14641054049807e292402480210e16010c01a81b108f611bc21284210846146428f871b0a1a15cc51d8a3f0ffa28f4258855320361c242628f511a0e341451188b5228e1cac40580a90c16185452140498042010c01a81b108f611bc21084750a3e1fc43ec8a3f149214642868573147607042d185531ec901160108525008500fe021803f06160c3412d8021008614944b0403f807e008414e8043009211f4026804700890136010803503621f443f181ff07a6022c01086ed053a1c2c01a81b112fe1d8c053867500be091201fc0210e16010c01a81b108fa11ec2378421007e0b143799147009a147c3ec87410a3215cc02780591c8a0a4c009c47b08ea0084021850d0a4a11f4162870b0de6451c3a0831d0092))))) (q (q (q (ReplayFast.packedGroup 6 0x327401ac5d91719001602080210002007470c8dfb0082008448c88ad211622a444a88b1214622ac410844f193e328464d80870926106c0cb8b47040e325494b80050072184407b84e3017e42b46ea853701ca18e4069825304e20a2c01a82730186049c08640d3a6860894705832b025a45e2010c001010e048435880d3249a008403f811308c5008600e8041189231346a98d49123218ec10988ab1aa242242e7802081a7034c090c0811ffe010461c924d0036354c90d82131aa1034e020801d0242385c92682130442034a090d20b249a034e02084930836353c6a28d53089e495c31d8213024222aa026c649040900060268000813f4664020924d05be3862026d24d002b010416f919d1c31000632b8ab1010e010400a854f0002034c8e0808100fe044c71e8c9108c6183435a87b90bb61dd457d8b09009a2c2c03f802501fe040404f804b158a083c84c40d3889e01042498d55233235443068d49207e3d342768b2280030054227808700820004040807f0226034c3068fdb0d6a077c72140d38afe12242a78657010e2c1457686b50f72176c3ba8afb161201345858585013e2bd456280d30a0213f429f91e2809b1edc3f087d915ba2b8c6988b068003153c22780410836312c6238d55233235247a68c39115622a40008009111622540e39107085a46dc37385ef07ad005632b8ab1010e010400a804d23823244050404d889e195c5588041092631346aa8d510c1a12840bb9257187222c4454801b11ea225409b921b236e094c7ff84ed0d1e1a343c786390b4e16b42ea84710a8a151c11b86b526e9005622786571562021c02080150102009403f80ff0226013471b8c8f0c1a118c35a8101241617740258e1315f6083c7a6909911522b1444a8587236d01360438113010201fc012844f0b62013435a8afd160a2bbc28981010a3e141c579804b15662c3457b861f09e22c0c5b081db15ad01362d881130cae2ac403f802501fe010408085dd00962bec107860d194242640b3804c82273fa443b4015889e01042498d551a9e18342d88535246e005445588b11152002c41088f5112a46dc87f932904a6238c195868f0f2216346ab81130bba35040b58ba0845700fc5ad4221a382385210fc651094605ec13b815d211e1a9471d878f1f8d0866341860d0d62306c7f48bae842b02046aa41bd837a3862109c9191152225445888f5089e124c306863b187246dc345858b24c10806093812d218235020f7c247254d077e2db85d915f907062be93bc81df040c0778ae8837b40146aa4121824235420d2c27302ea0132090d08901ca23646a081211a8d065e9058d54832b14d42d8935f266506361038dbe828f01ec9a540f18b7e021a036c48700f6011492340419a2e010202cc23d0195010622791d30082121c977805900da360464a8b8b10f101b60208487104a17b402c8f451b862e2c11a887b1fda018431c806d123222ac8448661045236449268f3e80db36e47d38207247649241d3404180b20104775806d03de246445890a301e2367c03c81470f26021c78e80c104a63e2423c81de81e349345c58f6880db010402c8d091a0e06f202cc04100b2121c9778bfd010e16fc48c88ab211244f47a284871b86124c20d806d038a2e2c11a887b1fda018431c80e51aba4934735406d923222ac2438dc30926106c5c5823510f63fb4030863901ca358c9268e8a80c308d489d80f100da042a02cc41b00b201847768b8b10f63bbc08e8e5680c3331c10e81bc80b3124c48c88b1214606340ca815f00f2051c3c9808700b21794672887b00c1016602c852f07ba2b949ac822b16a506560c689191162428c249845f032e06942f281c102a6092c6e18473171643549a185510d62094c0fe900116b20a2c0ca8b148383362c9268b8b1e4506966d08b8b249a3dba0cbc835010d063644f91c50276195c5588115849e3ff4071864b0229051e03c814710ee4544100805c82e316fc1ee934905160ee435c4041a576474c020801c8187224c0c6404180820b7c32b8ab118c206f2020d0811576021c2499197115622cc41d913d243216fc32b8ab1084e117c8e28127027605c47fe8041189e038a020c493232e22a444a88ab1116208489e92190b7e106c29b82c3259e03940e0855f0e4e17b42178001000a30e4020844123ca0434633860b018505c6093889f091a19147fe824f02e214cc2ae855f097e1d0c96c867f20fa066c2fc85ff17f206942ef859501b2065c6ad852d0e161b52105c7551cee2362102c547021508061138cae83ff362426841fb9e921e720fad1311a8d07ce31c80e483e344c46ff40c381863f3a0f7c01d1ecd07160e28b2f2449004e1689411002622320dac1b51c2d07b636e890720b6132a0f4c0192329079e1548d3e83c307f42498dfb0bca18fa0efc3490cae007477583dd04524a8c65841c58eaa197c0d641c38962157c3719170838344f48e2812701ca14dc31c855f0e860b8a0dec0e31ff906ee251813e83734d7434541b78b8616e471f41b5836a390205ec48b017906d67bc801c8337066c25483e109a106ce3bd8ed6821f375471e841b092616fc25688ab0a6a22cc41d88a911a220842f2812b10fa058c087941d221d06c60128324835b1d5488441ab8e0e1c2421f41a7891a192c7ec41a3999639720cdc3dd2531) (ReplayFast.packedGroup 6 0x44f4926800f040e00e406c80db01ba0144343806b11322c92035c095279203f463c817d200d01466498171226214ba01ad13d01a6385498f81f08043181c3c3808d0042177c353806a80432bac22f91910c02146457c861f15fd002e942800a803704ac96785370586070a005c4a300023294455882109264864017818700820234673800b18ea37bc0a684e301fa0044047809500e24dac6e2400b808200bc0008187011a339c005844f092632944548895252e13b4456908b0b7e003c103803901b2004c35b85d1125e006c57584e308bd006e2e892d70a561c7c8f6401395de2bf4564851f042e0c7c18c8b0d15ca2b5c1f191048017124c2278001194a22a444a93170c0e48642df802f030e01043c3808d233a117c6f78aeb040e17440c3808d19ce117c63e8e1b158e05341f1831f15bd00260008187089e010424980130012353c8cb84a1115620840108d5518723de400d800b011a42ac038936b1a8100868d0928503ea354c2f28d448013004c25080810002061c227800f0082124c20d8021123222ac45888a9104223d444a80351c6e183461c91b7001213b40838e35180618ec73f8e130d1614cc028918e820f323c0504035804a005c0478f1f02f644c46e7815d109e47bc1964021802600042278041092616fc8cb88ab227a00d40838081008237ec012801718ea00042df844f030e003c20d80a1012a008408e8dc4820f020478f91a1226237146fc800509a100d6000844f0926465c4559089227a16fc0098081006a041c010868701021ac46018001089e124c8cb88ab227a16fc0128041083603ec087845d218630440fe80170ba2086404a8e43244e3752087ce19023a0492010c44f0082390406980510041041e0008187089e124c8cb88ab104244f42df800f008203ec0878107259e12fc592808f0256496c8bc410f804a028400b809518d100d60008493089e465c4559089227a16fc0098041006a195c343810e806b02040c3803503e504966ff933f1b9100d6040802522ce117464c90192196083c0a640138002061c22780410926004c6a88e33226a465c04088ab1bee44f484480351c761a1c0208c031c2a1174040844f03be38f43588051182100d600081870082324409240138002113c90480130002061c02088ab006a06646a78023804a05ec0118016833344f400085b9008214d40d6819903e907e689884d08333010429a80010b7244f40d68657021f300c0cc81f0806b01040098035234238d2035cafd15de01ac22f403580264a1445488d10082004c00085b9030e124c8d08d53004a087c0bd822b0047475c1964013800216e422784af000216e40c3800f008222ac89e80230426328471b82151aaa37ec0878535035a004c70540238002061c01185df0002061c02081110069008e00081870082008c088cf790429008e02087b9089e00040c3800f092600d40fc81b5046e43fc994819704a6238c3068c390222006c0118201002e475c5628b91174a2e6c02387e90fea1fbc2898b8f17522e5c5d38b9f0dc60a144864201811a117c57641f9808201ac6a98e4100a3117403586b1089e183461c801b0432306c0fe934f00a2145c849406ba326144c8c84035806a010400085b9089e061c0078493036a43fc12988e3032e18340888afb00d62e820cbcca101423552088c8a9112a22c447a860d022100d602080010b72113c8ce80218d62354c22e8c10800300849428000804300d402081f90cae185c0cb8451092624544548895252e13b4456908b006a008404385d908a200bc22f8207007203649b1419783f2195c01a8001010e01040cb41f98082000401a81f3a342034a01ac1f3006a0084000808709462fac2ec84db25e617ec2f6845121ba01042498919115622c445488ad2112200c44a908b252e13b40fc820718ea3174565924083f300e431b80d9245507ce010800109064374020900509b6313462492f3004f128c01340359562008404380412332326401a40c98ca203220efd1311b2503862d88e8281a7007470b40bf8ba61eac75040218002010424980210cae034c22880e1003a02fc6f740e181a6114401080010082124c0708df5017f24641038c95116222a445686112146225484580bf252d03862288001010e038448c8c95115622b4303908b03be17b4311803901b2138c41290ad08e603220efd089226243f4268822708c903862288493122a22a444a9297115a422c45890a3192a00041038611017f00e405f80e08243138c41940e18d061a6c143828d075a0c3412e884101c1034e01086570002021c02080d30242065e00e8c7b18fa4d346a440d3991e3234069412182420082024c04903f2430a090c001010e01049058d45123222ac89e9089226209dc87b869b1a8e1d5446c820101ee138c3338469032a157c85685ed1aa216bc479843b02ee2ed2010c001010e0104249841b1562008464c8e351bf200742278919269a385c45588ad1aa6422c1038c950072181c06c84e3215a374c07286390193128c064411385be384a086c54d233d034e9a68d4e8043468400040058a6e1642000c0410042021c00080051c6e010448c88a90bb2328464e8403027238f46ea8f9b1825001600080410042246445580870926106c48982631baa07cc87a4001808200840008087003a001471b8e191942)) (q (ReplayFast.packedGroup 6 0x12240b68efd20be19da0b6c5b70379036e5eb88ab227a13448668fbb19d9026e0f291a1013631b432b8ab10f221ee412681e91a8a009403f8b110f6a417c9cd8cc4813700bc63686571562026c6f7801908ae2f5c455888b01b5026e3dc91a101060ffc0f7809b26fa1c2c0b6845f037101be3da937d02ea01ba0f4c7b90102020c0f7809b26fa1c3c9d68c5883cb07948d08abb1c5d07968d08abb000238920f1c4470cb1026e04181ef04d6099c12383ff057a0fe41a09183005646249cd80170ed6026a0f0c07b00c5036e06d842e83bf1ed49be8cf2834f123411e864b034e19f469387372099070e61b8d87180106f63c8912c83732fec60f87c3184506de32582370cf905f627c817c836b128c13d408b849a022a0d9c45703d1032e11b80ca822b2b5408a41ab89363b82050c15f0141038e56a80e282af0e1c0ab417d894205f2031c35500c5008e07d8022817f151c05f40518a8201420d0c15f2699066624481b2832f17e432341938e120f5a0abc1570811062e8d0908e81d7062c70040b581ae02e2039c52901d601cc05a418b825a372a0bec177223d05ee0438eb682bb0f7c0ae40d5897203520b6c44723264b1206ac0d509f905ae17c86c904064ca209ac13502d605b48898ec482e315145d84135826a3e5c765416d8b7616cc761416b8b8636542db8ecc82d320b42dc85f282bb2fb45f183571811056e1ef8c008223044404e414d846e0792088c1111c51037671480dd1c5504f609e8bb904ca2f941a98bee827b0f4c5ee8bb8826b3e9409e4125888e4e6496140e181c248da073ce7d01cd048e11e93be824304ec84d411d8a6e04b4921411382024a7a070c8ab227a038207cc09501f207340b681690245018e246823d00b204d40314059891a0162088c12d1b99043e12892b2821b1764244832f029603dc08684df058a4b5c22f90af0cd210ea086c5d9185e0cbc07b84df0eea3cf2027c16b009d041e1f185c1034103762d98e3081b717b46f640d780be056a032c487104a01940ec81dd16522c9c21980b9220a149459b40d3813a066c1fe8e90818b123478840af829603dc24184e909ae176496b90af032632da04fc0f70241025e04b8016811f467c086847123ba12dc90f4073897213f2035c3ff008f098c67a8f6b056a44041088479230501060c5900e804711742718438802b0ce43a0400ba68623ca004c4e301f602e2000c041004600540238001030e3de47cd8657163e002c004800f123222ac454908923aa38f469784e92482304c29091cf1ba901463b291e2808f011c00a80410046195c004800b090600040c3900509b602340284047804601046fd80150cae00240058483084e153c0008187200a136c69781bd011a10ec3588447122a2bcc2f682071162131c56490a3100622ec0ed8dbf0c6e20249c08ad6802b002c01180090002061c02080471ef20052023c0470012120c0118001030e010480284db011a4644028c43b0d6218349a78b04808f00240118041002b4664720400b80a2010400580151c2a010401182131c31005632b80230002061c020849300e5002e0118001030e01040da80150082008c00081870012003c04f800b1a91005601180410002061c0288449002a3de40888f171c79005601180410002061c0da8449004600240008041002a01ac04788cf008e1dd46078d22808f061c0db86b5008d023e2248023001200040c3804108be023457786b50bae2bac2dc82df1aa1011e0cd841115ca30045fd8c05008e147c5d6862d180d01ae2f68e4e802b008c0008187001e010400a819680a300242e580510082113c004853d0046000448c88b1115223d444a8657030e124c250806b1c3201ce4528111003901ae306863b037246da028c041004600240008187001e172c29e81b5094212240d990d7021646d40f584cf1f0d00d62eb8afc80474a1400480510906010401a8001030e44c4011808d248d01468d0801d008200d42278001030e034c70a8def241222c485191311bfe06340118d48806b127c004853d006a04fa01dc49f0a7a02bc2e687790e2200ea01ad1a100120104239848301a6246445890a3115620848d080090002061c020801d1bde4f146e491311bfe03040c6812904a635245f4908f004a0574115808f23de43da010c0c501aa035a009c33d286a4ad400b400b98fa0282004c009003e01040058013187238da009c0410002113c0108e33002638d490488b1214644c4702818d250a37d2010c4a30082323c0008187001e124c0098e351232325445288b10c0e384c85184e31ab64f7c010826f041a00d465b902d08e617ac35286d50f5a0b641a081e2806b1eac42440219bea081c6df91311c09004e020919d0225002e004802f0002061c227800f0082124c652924d115622b490c913d2116002c6508e19233a138c72080131c7a4c7c705833d286a15449e4902d03fa025c5c180388027010470c919d194200040c3800f0942356c00982631de1004e0208e41000216fc2278187011a1ac46fd81e11592004c016807280174a1424980410002002465288ab030e002c227802f0b7e22a444a9317004244f401a8df71bf24c7c0fc40358002061c004800b0082113c01785bf0926329490c88a9112a4c5c01088ab006a138c0468ce70c2206ac459883b115a422c45890a32112) (q (ReplayFast.packedGroup 6 0x317405840b58a6a121c412817b1ade2e2c9a780b91d91015600a879b002a121c02a93992166136c86e85fb1602055405d81450a42371c05890af023631740f3878480ab025c00a848700fa02d422384e3104a17b402a8dc3013a18cc85b931e80ab121c6d882071b860274678822907ba0cd4740806502c601545c98bab17920f0c27381848173183454d9210816b2b4400a40979c06005603e8015011a025c2418c871c62322c6a682071592136c86e843b0bf602d462e8acd23c608a48e540b583b210ea04bc4e3011a109c6a68de11c3a38a422985b515e62bbc57e85070a42147c57b8ab3161a12c40f69388802b138c22e843508e611c48499005106e009430185fb203203ec865820f002e076c04b80d5012601cc05a852d0bbe1c2c3f287db0daa0054180409b87ba2112045c63b12a647ea044c651237209dc439802b17d24ffc87b407d80fa02240008ef68113026c0458bfd0111022e03e80011f0a022c04dc07d000200747a9408b80fa021c03e80891c06022c2df80011b523df422d8b011b2600cc799818c8117121c0008da9221622c4851818d1b86364a044c08b00fb01f468b8e2a80fb01f404d80b91c56121c0448733018d02e66c48e2a81373e447808f991c5636246c98755045208d45e940898f16310c301843a80fb00747ae40598f72013c03e8089013602e402c8ec5026a057205cc0b901121ee4027809b021e170c06d80dc821f02e404d8089009e1ee42ef85c30f72056205cc09b0112013c08e80598172043c02c40db891a036a08ec089009e01f474a87b9026a177c08e8d930822056a08ec89f0135022608e80890135048600c845726d1047603e804f0f7204d42ef809b241e092408e87b9113e364c90683e118020a6c0d3411d809e1ee409a807d23423b547628ecd1d5e35cc24b8457113e04846c9811d0c25026e03e8e2b011601f604d85f700f9043e11e8143213502e63c08209021e1c2c3dc82ed05f21c342098c4080fb01f402780b9013645ec0d781571dba1ee40cd84110f2212248d08c0b1dfa1ebc82f86770d861b3496f4157835e1e4424487b923422ce476e84110336302a04dc0b90b76013c3dc85df02ae026c8e980b900fa055c04e83e1009e1ee42ef85bb234205b40d7d1a11c5d055e03e80b9009e1ee42ef91a102ae1e442dd81df186d055e8d0815682db1e440e14157913e38ba05cc07d009e1ee48d08ec90f2202e48bd8edd0822034c0dc8c0a81731ee42ef813523423b243c881c3186e1ed43db905f26fa2fd461a835119e6027203ec0b91a2e01f206ec0dd013501f603e8157017209f42db804f0f7205762ef8159913e026a0abc04f010d036e325823d238a15b433e40b980fa16dc02780b90912021c99888b111aa036c00091a11c49036e3e78743036d02e603e827d0b6e013c3dc91a10bbe021c06d8afd0f22023465080a080fb01f405c85f7021300046f840b9a3a6013c03e80b9010e0204084816d1ef238048d0879101021ee40ae4109848e19e42f681b3189a055a06dc5b70f72042205cc07d009e003c3dc91a101721e440d78def1d1a331c06d810f0822066c60587b7178a2e64a0181631cad043e087815904a248bc73641afa342013c03e80b91ef2474c707416d8912468410a906f036503762448b2a817338640448eee80fb16dc02787b92342177c06d807d010e026c1a480dd0f2230dc0e187b50f6e361c3d7905f0171037644f8dfa813710440cd8c0080fb16dc3dc808702da16dc03e84950b6e085400c8457013612b412390f31155036e2db87b901b637bc7468eef091a1e4461b81c3167209440cd40db8b6e1ee406d80dd02db1e44084cc3703861ed43db8d870f5e417c1f080b987b20f445fa8723186602e45d140dd80fa386206dc7b91d6637743c8848d04922ce461b40b982c6063c8428001163221ac288851d118230a44818c26813716dc24a91f325f222ac89e809b00fb01f457e409b9c6e2fcc705404f809e2374027816d1dba013e027809b21d638ac04d90eb009e195c5588c912672467c23b84711e29026e027809b03c238aa04dc04f2342026c05c81e11c6502e606d81e11b2623a405c8dd081b72aec71e40b98a6e042204dc04f18da022e0008e20809f022c46e804e8117013c244808b0195013e06d809b011602741ef81e504fa1e443dc91a1037a43ac71480dd0a6a4a543a8892d227a43342ad8127097e013c07b80b9242a06bc60541bd8f2206f40f08e28837b02742d99295125a44f48668abb0221022e04d81e518da1ee48d0864b047605943da8e1d01164eb20dcc7b7265105b624480ca81b7026c8bd80da82bb117c9628c230f6e361c82f8bf081b707846f9409b8f72468404d87b71dfa4df4112409b82ba026c0f2879102da036c3c885b7186e06e40008b111b1a07241ef8c0a837331b40008d4a82db00bc22b845f1845057604d87b9234206e4244816d0f6e3bf46c3905f167219dc000824d03ba057478c416d837205b40f241b9813616dc0f2849d0f221ee48d081b90f6a4df40008f511d4e22c446a929519e63c620dcc1e50f220004588807b1c1d05d60008ee68137026c0f287910f72468455d917b1a8a01bc06d8d4480df01fc03740db80fe2c4204dc09b03ca1ee48d08abb22f637bc00c845717ae22ac445931b085e12fc2f680db1bea) (ReplayFast.packedGroup 6 0x20ec4558821227a04ac9679321033e12fc10d40218002154467a8cff068200ac04980d1004101fe33f877700dd01c61148e2c809f000470f402980fe00a4027404b833a012a027c04f0202009403f804b041e4f2c05082ff012100a6014807100dd024603f802501fe06943258237203e45b2037c6b723421ad2027c377005301bc8b3806f00524704027408f8bda46a2037d20b00dd021605583d508d24d7c253406f810a000460180290f7233fc03f91c103423d4c03793ab1ead02161368085269609b47fc808f1f2600a43dc809d0ea23fe43c48090811f09b4042934b011d02460428b0e811f09b404280291ff21ee404e87891ce901f61fd83ef060100a68e0802880c7194497390f68053006c014808500c500a600d916700fa023c014407d803600a403e87770bba10048d087fd0f6e1ddc200814901b901f60328fdb27ea10642ee91a1110e04040c3802f000238846428e1f1c4a320c63f85b10a6a01f40758b19150a4d5c5bf80df0c82190c26184c1231900a600d80291a7234ec7ce8f7b23423e8c306807f004a01bc07f80f51fd2083c61f9099174a163400b80d5185500a6645807f005201c60a48112805301fc06385dd020200a49ac8025026201c404881d280e306a4038846d019500a62ee8101059200a206ec23b0745031e645807d81e604cc2ee810100fe03e201ac8c7259d006e009801b00633c0c0008ef8803701f40098031018e00d400d84a901ba12a400085d709b6021c8b085b91cb22c040aa8b710252134206ec4db2752334c243879702aa17ec573401b806200d4063801300fa03840b48001092a109c77a8087199a380c6be80cd1cb2058c5688447232e22ac45480dd251244f441088d10e9218f400d940e819b116c06e8755019903860098eff018e3a44018803500fa380c6bf80a91cb6014c779801f0a6a2b4427184472752228478284a301c216ac0a98ce881c33bcc11392e30bda04ac02984990b6a1d549d086650c72234c5e8878f1b09033694d84d0806b004c06680130069031e0188bfd018d037691b88ab211244f42d885350abe038409384bf0b564ea41138ff0818f004c01880c7019b00740ba40c797fa00d201bc0f71ac900d600e8ee88063004c00ac1091be5004e009801d017600dc68b80cd003a00dc009807d002a00c40468e1b1bba16e401a4031803a00dc0098031018e386a018c0dd0026007400a807d019a00dc6a48ce91c32372429d805319861254617832f01ee1d0c8ad88ef212a27ac4ba88b103ae12ac01889d081bb237401b40cd806e34a406640db85aa009411982d1002e4cec7b840cd819a233c01b40cd819a01f424a801d006e004c06d920101ba12b4459883b1bfe372455b8ddc81bb16e404340db802600740668001006e01f40af802500fe03fc4a8895319fe3d640da85db1eae2bf400b80d515ee16040f18e7e819b00dc6948014818f1de47d94037802600dc00e80bb9ebe02e60008f54805336ec0e681d507ee00a489f8017019a067201bc0130172007401b809780023d4201bc01d0172004c04b807d006e2e2c05d4003840e000a05dc001092a021c7ab85e50c763c6494d8e6f02c64a2201bc07d0172025c05d8013018d000e31d9261000600da063d2c508be01ec57740bb810a254c4a881c1046a44e456681270cb6065205cc097002601f400e8f5b01723aac5c58f610176106c7a740bb8c76127405d8229013a4a6c738812b119a07dc463832b18c6325a05dc63b093a08d429a89e9104e42e42f69435013902e603d934b013a08a48758e7100a614d45c582351ec227ac24e8d82816f20041e287f6816b06b485b8632812f00540098073803a01960008e0e802b007470880138026380c04b4013802601f400a8065011642cc2fd8b010a5e437467780011a423e346d58c5d029e021c2dc910b1166062441d80b480cb025c009807d002a121c24a8dc30a5e2ff4043807300023dfc6d5884b025e116c10388b300ca20ec09d80b5956e39ea058cbfd010d025e00980150117000471140738b6216e4767401380e6380c00940738026345c03e80150026121c5fe80870b724cc400088ab115222b4844908b171608d403980b70bda370c04582291e523cbc29a863b24c2000c8a08d8c8007000c00381c08117000479286671f021d547974073800216e45438a85179e08a46c48f2900e63cba044cfb7275212fc2238b7e809318cc597820a8027005403e8089009240140438001001e125470f85e51c02009464280128113005403e80490002389c000808d12a2125404385b926622bf445485d71c3e022c2f28e2501123802047c0011c4d01ce31d81c0809301f400a804900ab02bc0a58bba809303dc04f84e3215a0122028c0e7246d01260008e1f000203ac0ca87551c01005600a807d1f42012402a8e031eee121c6778d3300e63e4c26d80512166175c816853f016101ce7638db5090e16d46e184e3013a33c47428ab710622e2c44a923b1f3d01565fe80499c5a005600a8bfd002a012464380ae8093005404f80491c3a027471480731c5e322c643805480e748ec83d9290809301246a64055811e33a2024c4e32126117400a810123b617ec04f8023009202740df822900e6076c0ee8bab173a2f3200ac097002a01f402a80b51d8642cc7658ec30bae32e465e90dd0bf6)))) (q (q (ReplayFast.packedGroup 6 0x116c0238005040e00e4000808b04fa195c6428c81000e388424a84ab115622c484488030006120c26d90dd20f217b42fd863718ba06ec3588e25003618ec3c88e890f7249043e485d9011a365a001c08b000200e40038e211c3e16c40018e250d36024470f809f259a38040758084800714d422d8047000a022c24a84ab115a422c00188a8800f00e402380050002320422d808b04fa195c25080071c3e120c26d853d0b9633e42ba92870c72008459a84ab1c4a00cc34d803b02a20e74037808d159900866408c85004222aa003c039008e00140008c81190a116c10380071c4a1a6c04880bf0ba605dc04488b121460a1c1298137002200ac016809f1ab6138c70080fd196e029c1808bb50f4e389a044c039008e00040038e250d3602440bb80bf1902321422d90a1019e389c4858089125d024622d8047000a081c01c80011bbe03c456180b121c203641ee818f1c02347c16a80911b95001e0238005000200e422d808b24ae22ac45488ad2112422c94880071c024cfc6e54039971600e2065c22901a102c697d9096815708a47d440398116195c023800504fa1ac400080ab258a117c7ab8207166a4e9c45588b1115222b403d90a3211605ec0c680391e3203645808f511a3e001c73740ab8002022c0588f8f02f62c04055808b008e001432b803300023cbc10381251e6636fa058c0b117fa121c02380050002022c0bd820708b62cd445588b1115222b4851908b031a00e406c8dc31e52001c27194071cc902c6000808b1f0202c400080cb1b123cba003c497011618ec02380050a6e03949308007228103462f2812f07a901260458047000a12b4455913d21120122045c08b01be00040458047233a366a045c08b1a2e03ca045c00101a2022c7c58b8b01e700040688e22811700040688f7f01162cd4459883b008e001406880011eaa121c6908ab1046a1e747f6807b010e03c46e1813b104a14bc73d80610c062adc41c8d5b1f0903460688047233a000467f809281c701ec90d40d1a33a011c03240998a92042a036c6730215011e04c8bc700da034412a80011a9602645e380468133038c44f809881c7038c665809881c7045404cc0011a96038c00091a1013234940494099892e026409040e38002115c8d08e25092e495c456908b0242195c55885ed190a006411b91a301fd038611b932921fe46a40a68ceb078e0fb2068c0d123a601b2068c0e100da011c0028fbf010e45ec00080d1001a36aa070d07700db011c03640518d62006a023c0e1000a0074023805123420384002842709521ad402c4047800a03848d0805101f2011c07a81210bda115c00c8f41097e1dd409184cc80a305bc023c0e1000a007408080f501c2001400c8457083246840238e931e16125c08681691e124be40d988ab1152222c2168f0923423c2c66a81a30dce234424b8053119a071c2f180f2808f001407080f5020204340b4889f09a2332c02384570032468407c92f91156222c21785ed091a08f432580e30cfe397c3a18050821b03d444f93af022904060708005003a2aec07a40ffa1fe0534169816681f3125c24a8f0e81eb038408440f38326503a073c64b021500f6386803c81c3474c07040e388324be4455913d0a6e434c07240e1a50a03848bd808a81c31e5c0008e25190a003403580868127038c7fe4005812605d40028b8b01c100160708093000a000477d8ccf04c202ac77c4027804e41e2070c09302110016049800500023bd2057c1511e61024e04980af01bb00046cd40af8126001406e9251250a001404980dd015e021c0688f79001a46646d540af800a024c05780dc80d7020c035907681bf00046d540dd8002369a049d1d3012502ae69790792462111c2f682271f51024e94280050156384c70c80931c3203740868e1681bb31f431d80dd1c2a176409c8dc900a614ec9088e0e81bb0904707878f035502ae00280ab2332037404380011c46003471240dd8156176426d826320ee43d40a88e608157387c71b917b2476226c47a8fff1ef2007c2288e35015618ec8f081ab04a64ee471985831142014c4898dce815f1e5c0574021a1124902002c021000a01b2066c10306e101b60008d7c800b00840028175021200048d08ef900da021c06581fe8113151401bccb7205a140421b4005804205d40108109000233346648efb092e00dc72c805301123be431d8bfd010e03c4002812b01b9022600080371cb214dc24b8abb010e03c40958601011100de00080371df203349d78ef6806f0004875808701be3bdc250803681bf0504268812f08b622bc25f8cf0808f04bc0968612806f471411e811702fd0086010803723a600049428dad01be1e5c83b83ff0106316402340df810e00348ce8daa81a300046d64005895a22ac89e9089038a00143094037804200dc06840dda51205840634037a3a61e5c06e800d010e41dc3cb803701bb474c06e917b08a23de405585b1080638ea06ed1d3233a388a01bc00d010e0ffc04186570d06098c11682b90d5e177401b40d1a50a000490140858eaa0212065c5bf158622ac89e90890389031e31d8537092e4cac34288ab1152107c20e913d1f62157c80a87530e9221c2010d1d3004102ae91d8f3727b9008601092851c3241dc049c0931bb9021622d8084812700348bd8e1680431e5c01040919166) (q (ReplayFast.packedGroup 6 0x26e26f801280bb03d405c8229012602ea009c05d018e02fc00280c301ea026c04581630182195c06c80cb020e004c5c586b081b302fc002805d0186030402480f5018e026c045816302920012060c005004602ec11e92310181026e002813b0136471405d409b800a501c06c8d17019603d4063809b02710176002805d01c1030e8e9800480bb00149d7805d02a6030a070d1d301e9030e02e80bf000a008c5c580c302a2055406540c382de030604380ca80bb022c002805d171602fc060827d000a030c8e281510d66032c2458fe0818702748e28235017608a459f405d81860012007c8a7105201740fd8069001d030e7e98473049602e405e90d502ca474406140c1800a04ac09480cb00932c0404e404780920302011c0470046001402380dd9806000c05040d782020282024c06f00b1011e8bf802301024aec07a80791ffa02ec01480bf0162012431d809d045234a406592912172239406380cf11e2011a024d2bb00f202e40128131268211b488680491f11008e04090050052117401180fb0e221c2c29640878086021c8ce80b8810f08dc56d809301fe0012021c427010e00748d080d7043a03b402180e1012643fc7f3845f025a023457640d7810e007401d80d700c31234325889f199601847fe40d780ca468400c80d1901a0472043c087250a03448bd80f881a33de48bd8124810f00ec0688087111e195c8e9814481a3474c0868109025e0562043cfdf010e109c8e98657091e03440dd811f0a660414417810c81a3195c00640878cae474c00691d301be098c8e9810d0ca23f7c98f9101013900ee01d80d1010e00748e9810e816b024c0874087821e048c049403b810e02d401d4077844e08a42d580771fd902d609180b500d64a140ab40b589c6037429a84270042035c8d080fd021e04d49d480390bda16d405a814081af0374055919d01fa008429a8427021e04d46c48039013a16d40ae40878246049c01d84a101ae02ac0b684e31ab6021c07e84851635021e01080730936106c0ba808700a614dc6c1809d1b12043a0bad3af021d05b6201815681b717440bb80f72559035e5c5810e8047380c012802301b6035a0b4c89f0139059e31d81aa8217151c39c810a82c306648da415f8c763b8a03bc0770139057694890b703590036086811b001a04720adc08101fa003405541599e9602720abc08101563de403940c584a203120a8c09d025e02ec058822902a104d6014810f17fa04d20a8d2910eaa0f740a888eb03fa346c87c4151a5220f7442340ff8c02038607f802b01c1053e114828c829b117c2984149a7e6345c06541459fc6046a0a1c3dd0eaa0dca083c12b244e232408341419b120272084c12b021104e694d809c826b00a40684119a5221d542b040998c96046404c8132806f1c4401b40db82be036a099c2371d4501ae375806a802709f400940e78a8a05f2038c54901cd000600080708223000408840d38002034a096c0010d3d049e0008c5a824b00047cf41238002317a04ec001013904860008c86823b0004717411b800238b208bc0011a2504560008ec88227000469a410f80023532086c0011bc104260008dcc820b00047184101800232f207ec0011b6903e60008f7681eb000477440f380023c12078c0011dfd03b60008cd281d7000471440e5800234aa06fc0011c5503760008db281a300046ce40cf80023d3a065c0011eb5031e0008f5c818300047b140bf80023aaa05ec0011a0102e60008d02816300047b040ab800236da053c0011f29025e0008fa281230004748408b800239c2044c0011959021e0008d60810b000472d407380023692032c0011c39013e0008f728097000477940458002345201dc0011b6100e60008d6e804300046bf400580023842001cc8b00030004001916b000900060008c85000a0284001400f84462d1400b40058006300c01c80b90006300c00780050096000c13e80290072021c0008f53008a00ec01080790f263c62022c00304fa00a40439331116620ec45890a30b72000401c8b011e32030455b82531cde050c0fd4005800a0112025c03900c9012613882d1032100862df80ca801f001400e8003000a00a40078021007200047a88e0f19fe03c401284a1243a01e47c491590362012c082852115fa47c43584045807205d201dc039012d00862528021007201ca010c02100060aec01cc0031c0602140019005009e00e40248001008a4684019803a810b01240844007976a001a024d285008b000c80280010089011e25091ab23c101160018e031c3e000402280031c063892022c001233a000c0408039092e00ec70180028077000c01480871be238042f28e22807300040018fd700062f7c64280da8043429c00140058102000e0238003000a0372003c5a90b4e15140034005800600046a58b8b000600040108da7000a3e3c04340058072000c00080211b4e36b40238005011616e42e18da91b5e14f49cc80bd2166111c6c685ed015500e600180011b5a022c0108da7008e00145808d8d045203b479240218002000c01085b10b7a03c46d48daf18b23154071817700f61284015802d119601d2010c001000636b49f28c57011612b402488ab115236344108045253635b46af812b092e18ec02982c3018e05847d64003808e000401c80031c1d001e2a380368007) (ReplayFast.packedGroup 6 0x4007801d2342003400480190bee0342000c023000220d40024001804a1ee401180350052002c0038bfd233a4b3404f8111013a0144025811b002a1d54019800108a6081c064832d0c0e0cac98b8897113621d44018375220a18d2012c0230052002c0038047004a20d401f804d0236037c0af811c808f4674023404b81d62ff40654025807e006a011c0290016109c00e8019004a03dc213801d000e468444380290016113400c801f0bba012c22f85310a521c7c27680d50046110444b888b011e10ba025c01d000e468444380290016113400c801f097e10b44448895163a0074014800b234246040254035829643b402a8005003a00d426f8e68806b00a40058427003a0064012d1a10052002c003803f00b201244068096801b0434006800f090e380c0059157001a003c2438035104a17b40108b8b02290036012800b003200748d0800d0229009606b801c804705cc011400d801a0092023c00d008d016e006807680a30034028401b801a006a02bc00d01a5012e006812c80930034254401d801a0072020c00d011900c60068030807f0034037403d801a03ca01dc00d01e100e600680ec806f00343584035801a0242016c00d010900ae0068410804f00340254023801a085a00ac00d00290086103924b247500368e9802122f6474c0064021800601aa006d285001900461ee85ed2849002e087800b00f6008401c400b9fe600ea003c00b000e015c0bb84a1004648542e9802b00f6038c8ac93b9004e004401e810b0e72088c081805b039900ae0168057000e3cec0158023242a4ca2016c02d0a9e015c8e0803b00461e3c2508035006e151c39c91af008100de02b802301ce174c0039215001605dc3d883cf044a11cc01b8696805b008c38684a1005a00fc29e92870e72120c29e84a1250e002c00380e709b633e40b0843b015e34da01fc023005a03ac01ac00700ae128403d84870216009a016c177005a03ac2e9807b102100b687680051e7605bc00e4023800e3cec03781770ba62ed48e385d31d42151c0bb85a701ce2ed400580371e7600ac2e98ea102ee2ed4005847f101e05c48cd400b800e015c0bb82ef0da21ec42e98bb500bd001e003802d00161e5c5e380bc801700b4011800b0a0a001c0bb85d5101e128498a807b010600aa016c0350046002c28284b502ee17544078057094213ec5e1802d0ec61b540cb8049039e028c01f861a80930fdc20381d1201d00b602b800b004612d401a8503178613ec0bb85d5101e128401687f7100202dc3d084070daa403c0e88196805b002c0118035096a140c06d809d02ee17544078bc3236a128428284fb00920fdc0164049a012175425081cf0ff602b42ce88f300da04f201ac4e5004500b62038ae8800f008c26d80230016015c280919309c2470401d84b502ee175440784a1006a001c3d087a9006e40b436a84730bd6238c30d82e9201d008e0bb85d5101e015c8e084a100464644073802d007600d4003878f0f4232dc2438041823601940b3811c806b2fdc089808901ca045c66f8cee805b3824011c0571e76008c87690eb1576051c00e809d019e02ec05880cb011601743aa841b0936204a011cf3b004600ae00e80048047008c0bb85d5101e2f0c01590ff111a01a40244023826205dc2ea880f004612842388179001613ec8e0813701de223438f814c8047486c04180e3000a007407381770baa203c250803500e2192c0118132801705dc2ea880f09421a5c2d285a708e2151c2a287a91e76002c02f8cb7005a038c002801d00460262016c011005a00ac02080e92149017e8e381208017017c02b81770baa3cd479d800b01c612842d285470a664a9406d80628047093499b802280c712fc04e8111023a03ac08c81330235017e79d800b01c60052005c5d502ee12842d284710b4e1ea48e385470a661a5c79a92a5101e015c02f800b0449017e015802d00d2017c111916d058e01f40e5405f846e08cc25f801d013a044427180b1017603d408c80ca80af43f413b805708e2242c8048f1b094208cc037806280af128409f847f00ae0dbc0168f1b104a415c13b818a80af468478d801d016601ec002404d84ee194445190270449009e3d88183004d012617582e9019900a60408028802f420455d81690122005c017823d2462021c078403589420132013c3cf00e90096048880d02f5008e03f867a8013061c00b809d0042002403c80c518062b0400740098042061c00480dd001d00260048021821e00ec0248017802e00ec0128021159e005c01380250042061c011800f1f7e056a013c017004a45ec0104025830e008c0078017024609f405a801c8047005c0938123004600ec24190dd004d008e00b803b0906008c7f5919902b5008e00b803b2332005c0c386b10076008c68b808c804702ac152861b08c601ca00bc349030e009402f8009001e300c0b580a08013009400b8023014602940044013825e03aa007c0050186370c00280c1018602fc04d80cb016211cc24680bb0f26015c067841b0936004c31d824b275e022c029812b0a6e003a009c0cf0836001405f8013097e0304058809b0196030c3c9848d017618ec23880b9017a031c2da84e509a6019c04588cd0069019e04a9229067e019c57040c3800a03840608005013602fc06580b901260542060cb8b0009))) (q (ReplayFast.packedGroup 3 0x2b9c25285d70bce014400d90af1b8e1f4c0c040058002000c002809d002a005c018803f0092015c015874f1812345c3c44005800600540008017003a36240074003800a001c6c48013013a000400683dd000a001c0018ad1088e00240178487104a17b47a282070042029c092875500b65092009cb8b000f00040068009005e01040028007023a18348ce8037054a4722003c001001a000c07591a102361a6c004820722620cb404e832b00260f740a1912b029d000e68b812100060014697844720f217b42418001001a002486e85fb18ba00840dd811c800b0004007801d000a0184000800d001200bc02180ea800b) (q (ReplayFast.packedGroup 2 0x740a3800e800b00740148e03001d000e04e800b003a0004013804f01f2033c10382290eaa2ff4243817b00222092000c001001a002400f8003002a005c00e800f08a6001400380a90059001e00b80310076014c29b88a1171600f2002c0050f7200040018015002e00740078487104a00e43cb84e902aa) (ReplayFast.packedGroup 0 0x6000403240039a2e00040228093000a000c6c480050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36692 : (runProg 6 (evenMask 217) (s36692,get4 s36692 0) p36692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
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
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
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
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h38 h52 h56 h71 h74 h82 h85 h99 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s36692 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3316,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z999 52),Z4404,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1648,(R Z5734 u56 56),Z1648,Z1648⟩,⟨(R u82 Z2586 82),(R (R Z6983 u6 6) u99 99),(R u82 Z2586 82),(R u82 Z2586 82)⟩⟩,⟨⟨(R u71 Z385 71),Z3615,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1203,Z4652,Z1203,Z1203⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6066 u6 6) u99 99),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2805,(R Z7371 u104 104),Z2805,Z2805⟩⟩,⟨⟨(R u108 Z609 108),Z3841,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1393 91),(R Z4887 u8 8),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2251 108),(R Z6538 u104 104),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z2998,(R Z7662 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u71 Z768 71),Z4128,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1532,Z5184,Z1532,Z1532⟩,⟨Z2383,Z6823,Z2383,Z2383⟩,⟨Z3204,(R Z7785 u99 99),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3443,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z4468,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5784 u56 56),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u52 Z2650 52),(R (R Z7004 u6 6) u99 99),(R u52 Z2650 52),(R u52 Z2650 52)⟩⟩,⟨⟨(R u74 Z491 74),Z3665,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1238,Z4704,Z1238,Z1238⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6096 u6 6),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2855,(R Z7436 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z668 u69 69),Z3880,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1426 91),Z5067,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2267 108),(R Z6592 u99 99),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R Z3100 u116 116),Z7694,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z801 u8 8),Z4192,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1549,Z5293,Z1549,Z1549⟩,⟨Z2428,Z6845,Z2428,Z2428⟩,⟨Z3240,(R Z7816 u104 104),Z3240,Z3240⟩⟩⟩,⟨⟨⟨Z176,Z3539,Z176,Z176⟩,⟨(R u82 Z1133 82),Z4532,(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z1787,(R Z5869 u56 56),Z1787,Z1787⟩,⟨(R u37 Z2712 37),(R Z7034 u6 6),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z524 27),Z3719,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4765 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2122,Z6450,Z2122,Z2122⟩,⟨(R u57 Z2929 57),(R Z7460 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z705,(R Z4004 u8 8),Z705,Z705⟩,⟨(R u85 Z1487 85),Z5105,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u101 Z2310 101),(R Z6715 u6 6),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3155,Z7722,Z3155,Z3155⟩⟩,⟨⟨Z819,Z4264,Z819,Z819⟩,⟨(R u91 Z1584 91),Z5443,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2451,Z6881,Z2451,Z2451⟩,Z3270⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3575,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u85 Z1176 85),Z4588,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1878 37),Z6008,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7342,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z3794,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1372 27),(R Z4852 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2157 108),Z6492,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u57 Z2951 57),Z7637,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z727,Z4060,Z727,Z727⟩,⟨Z1513,Z5159,Z1513,Z1513⟩,⟨(R Z2354 u38 38),(R Z6771 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3184,(R Z7746 u104 104),Z3184,Z3184⟩⟩,⟨⟨(R u82 (R (R Z932 u66 66) u81 81) 82),Z4332,(R u82 (R (R Z932 u66 66) u81 81) 82),(R u82 (R (R Z932 u66 66) u81 81) 82)⟩,⟨Z1622,Z5602,Z1622,Z1622⟩,⟨(R u57 Z2490 57),(R (R Z6938 u6 6) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3299⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3339,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u52 Z1009 52),Z4420,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨Z1652,(R Z5748 u56 56),Z1652,Z1652⟩,⟨(R u52 Z2595 52),(R Z6989 u6 6),(R u52 Z2595 52),(R u52 Z2595 52)⟩⟩,⟨⟨Z393,Z3632,Z393,Z393⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4660 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z1939 101),(R (R Z6071 u6 6) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2824,(R Z7376 u104 104),Z2824,Z2824⟩⟩,⟨⟨Z621,Z3860,Z621,Z621⟩,⟨(R u27 Z1398 27),(R Z4896 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2255 108),Z6548,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7673,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z778,Z4144,Z778,Z778⟩,⟨Z1536,Z5190,Z1536,Z1536⟩,⟨Z2392,Z6828,Z2392,Z2392⟩,⟨Z3208,(R Z7790 u99 99),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3449,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,Z4484,Z1110,Z1110⟩,⟨Z1726,(R Z5819 u56 56),Z1726,Z1726⟩,⟨(R u52 Z2657 52),(R (R Z7010 u6 6) u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩⟩,⟨⟨(R u74 Z498 74),Z3689,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1242,(R Z4720 u56 56),Z1242,Z1242⟩,⟨(R (R Z2033 u8 8) u38 38),Z6246,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2889,(R Z7444 u99 99),Z2889,Z2889⟩⟩,⟨⟨Z674,Z3885,Z674,Z674⟩,⟨(R u91 Z1430 91),Z5078,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2271 108),(R Z6600 u99 99),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3111 57),(R Z7699 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z806,Z4212,Z806,Z806⟩,⟨Z1553,Z5305,Z1553,Z1553⟩,⟨Z2432,(R Z6851 u99 99),Z2432,Z2432⟩,⟨Z3247,Z7846,Z3247,Z3247⟩⟩⟩,⟨⟨⟨Z187,Z3547,Z187,Z187⟩,⟨Z1137,Z4548,Z1137,Z1137⟩,⟨Z1819,(R Z5954 u6 6),Z1819,Z1819⟩,⟨(R u101 Z2734 101),Z7297,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3743,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4795 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z6457 u99 99),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2935 121),(R Z7466 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4020 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1500,Z5128,Z1500,Z1500⟩,⟨(R u101 Z2317 101),(R Z6721 u6 6),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3166,Z7730,Z3166,Z3166⟩⟩,⟨⟨Z823,Z4284,Z823,Z823⟩,⟨(R u91 Z1591 91),(R Z5460 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2461 u44 44),(R Z6922 u6 6),(R Z2461 u44 44),(R Z2461 u44 44)⟩,Z3277⟩⟩,⟨⟨⟨(R u71 Z332 71),Z3591,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1181,Z4604,Z1181,Z1181⟩,⟨(R u37 Z1885 37),(R Z6040 u6 6),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2784,Z7350,Z2784,Z2784⟩⟩,⟨⟨(R u74 Z592 74),Z3813,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1380 91),(R Z4857 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u74 Z2161 74),(R Z6500 u99 99),(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u57 Z2955 57),(R Z7644 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z751,Z4084,Z751,Z751⟩,⟨Z1518,Z5166,Z1518,Z1518⟩,⟨Z2368,Z6782,Z2368,Z2368⟩,⟨Z3192,Z7757,Z3192,Z3192⟩⟩,⟨⟨(R u27 Z941 27),(R Z4353 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1630,Z5636,Z1630,Z1630⟩,⟨(R u121 Z2519 121),(R Z6944 u6 6),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3304⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3353,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1026 82),Z4436,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨Z1656,(R Z5770 u56 56),Z1656,Z1656⟩,⟨(R u52 Z2604 52),(R (R Z6993 u6 6) u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R u1 Z417 1),Z3639,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1230,Z4676,Z1230,Z1230⟩,⟨Z1958,(R Z6084 u6 6),Z1958,Z1958⟩,⟨Z2834,(R Z7426 u104 104),Z2834,Z2834⟩⟩,⟨⟨Z643,Z3864,Z643,Z643⟩,⟨(R u27 Z1402 27),(R (R Z4900 u8 8) u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2259 108),Z6564,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7681,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z784,Z4160,Z784,Z784⟩,⟨Z1540,Z5217,Z1540,Z1540⟩,⟨Z2404,Z6833,Z2404,Z2404⟩,⟨Z3219,(R Z7803 u104 104),Z3219,Z3219⟩⟩⟩,⟨⟨⟨Z161,Z3469,Z161,Z161⟩,⟨(R u85 Z1125 85),(R Z4500 u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1750,(R Z5843 u56 56),Z1750,Z1750⟩,⟨(R u52 Z2667 52),(R (R Z7015 u6 6) u104 104),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z3694,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1246,(R Z4738 u8 8),Z1246,Z1246⟩,⟨(R u57 Z2067 57),Z6302,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7450,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R Z694 u10 10),Z3934,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R Z1469 u21 21),Z5082,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2275 108),(R Z6618 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3132 121),(R Z7704 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z810,Z4228,Z810,Z810⟩,⟨(R u27 Z1560 27),Z5381,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2437,(R Z6857 u104 104),Z2437,Z2437⟩,Z3259⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3563,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1141,Z4564,Z1141,Z1141⟩,⟨Z1825,Z5972,Z1825,Z1825⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7304,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3750,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u82 Z1344 82),(R Z4827 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2145 108),(R Z6462 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2941 121),Z7477,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z713,(R (R Z4033 u8 8) u56 56),Z713,Z713⟩,⟨Z1504,(R Z5144 u56 56),Z1504,Z1504⟩,⟨Z2335,(R Z6726 u6 6),Z2335,Z2335⟩,⟨Z3174,(R Z7735 u99 99),Z3174,Z3174⟩⟩,⟨⟨Z827,(R Z4299 u56 56),Z827,Z827⟩,⟨(R u91 Z1598 91),(R Z5499 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u108 Z2467 108),(R Z6927 u6 6),(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3291⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),Z3596,(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u85 (R u71 Z1186 71) 85),Z4620,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u101 Z1891 101),(R Z6044 u6 6),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2794,(R Z7354 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u108 Z600 108),Z3818,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1384 91),(R Z4867 u8 8),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2188,Z6523,Z2188,Z2188⟩,⟨(R u121 Z2975 121),Z7651,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u71 Z755 71),Z4100,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1522,(R Z5174 u56 56),Z1522,Z1522⟩,⟨Z2374,Z6787,Z2374,Z2374⟩,⟨Z3196,Z7767,Z3196,Z3196⟩⟩,⟨⟨(R u91 Z970 91),Z4364,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1636,(R Z5668 u56 56),Z1636,Z1636⟩,⟨(R u52 Z2553 52),(R (R Z6973 u6 6) u99 99),(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3308⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 Z1070 85),Z4452,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5778,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6999 u6 6),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3645,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1234,Z4692,Z1234,Z1234⟩,⟨(R u37 Z1969 37),(R Z6092 u6 6),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2841,Z7432,Z2841,Z2841⟩⟩,⟨⟨Z656,Z3874,Z656,Z656⟩,⟨(R u91 Z1422 91),(R Z5038 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2263 108),(R Z6580 u99 99),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3075 u44 44),(R Z7688 u99 99),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z793,(R Z4176 u56 56),Z793,Z793⟩,⟨Z1544,(R Z5264 u56 56),Z1544,Z1544⟩,⟨Z2415,Z6838,Z2415,Z2415⟩,⟨Z3234,(R Z7809 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3473,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1129 85),Z4516,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R Z1762 u66 66),(R Z5853 u56 56),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2700,(R Z7026 u6 6),Z2700,Z2700⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z3713,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1251,(R Z4758 u8 8),Z1251,Z1251⟩,⟨(R u121 Z2106 121),(R Z6318 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2914 57),(R Z7455 u99 99),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z701,(R Z3988 u8 8),Z701,Z701⟩,⟨Z1477,Z5086,Z1477,Z1477⟩,⟨(R u37 Z2290 37),(R Z6626 u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3142 121),(R Z7710 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z815,Z4244,Z815,Z815⟩,⟨(R u27 Z1570 27),Z5431,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2444,Z6871,Z2444,Z2444⟩,Z3264⟩⟩,⟨⟨⟨Z289,Z3569,Z289,Z289⟩,⟨(R Z1170 u21 21),Z4580,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u52 Z1834 52),(R Z5996 u99 99),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2758,(R Z7334 u99 99),Z2758,Z2758⟩⟩,⟨⟨Z565,Z3760,Z565,Z565⟩,⟨(R u82 (R u74 Z1353 74) 82),(R Z4835 u8 8),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u74 Z2152 74),Z6473,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2947 57),Z7486,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z717,(R Z4044 u8 8),Z717,Z717⟩,⟨Z1509,(R Z5153 u56 56),Z1509,Z1509⟩,⟨Z2348,Z6764,Z2348,Z2348⟩,⟨Z3180,(R Z7740 u99 99),Z3180,Z3180⟩⟩,⟨⟨(R u82 Z922 82),Z4312,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1616,Z5587,Z1616,Z1616⟩,⟨(R u108 Z2474 108),(R Z6934 u6 6),(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3295⟩⟩,⟨⟨⟨(R u71 Z380 71),Z3603,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨(R u71 Z1193 71),(R Z4636 u56 56),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u101 Z1896 101),(R Z6060 u6 6),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2801,(R Z7365 u99 99),Z2801,Z2801⟩⟩,⟨⟨(R u74 Z605 74),Z3833,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1389 91),(R Z4883 u8 8),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2197 108),Z6532,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2979 121),(R Z7657 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z760,Z4112,Z760,Z760⟩,⟨Z1527,(R Z5179 u56 56),Z1527,Z1527⟩,⟨Z2379,Z6818,Z2379,Z2379⟩,⟨Z3200,(R (R Z7774 u99 99) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u91 Z982 91),Z4384,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1643,Z5710,Z1643,Z1643⟩,⟨(R u82 Z2574 82),(R Z6979 u6 6),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3312⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3326,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1006,(R Z4408 u56 56),Z1006,Z1006⟩,⟨Z1649,Z5736,Z1649,Z1649⟩,⟨(R u82 Z2587 82),(R (R Z6984 u6 6) u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R u71 Z387 71),Z3616,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1206,Z4656,Z1206,Z1206⟩,⟨(R u101 Z1936 101),(R (R Z6067 u6 6) u99 99),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2806,(R Z7372 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u108 Z610 108),Z3854,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1395 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2252 108),(R Z6540 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7664 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u71 Z770 71),Z4132,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1533,(R Z5187 u56 56),Z1533,Z1533⟩,⟨Z2385,Z6824,Z2385,Z2385⟩,⟨Z3205,(R Z7786 u99 99),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3445,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4472,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5785 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2651 52),(R (R Z7006 u6 6) u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u74 Z492 74),Z3666,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1239,Z4708,Z1239,Z1239⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z6100 u6 6),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2856,Z7441,Z2856,Z2856⟩⟩,⟨⟨(R Z669 u69 69),Z3881,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u91 Z1427 91),Z5070,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2268 108),(R Z6594 u99 99),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨Z3105,Z7695,Z3105,Z3105⟩⟩,⟨⟨(R Z802 u8 8),Z4200,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1550,(R Z5294 u56 56),Z1550,Z1550⟩,⟨Z2429,Z6847,Z2429,Z2429⟩,⟨Z3241,(R Z7817 u104 104),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z184,Z3540,Z184,Z184⟩,⟨(R u82 Z1134 82),Z4536,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨Z1788,(R Z5870 u56 56),Z1788,Z1788⟩,⟨(R u37 Z2714 37),(R Z7036 u6 6),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3722,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4771 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2134,Z6452,Z2134,Z2134⟩,⟨(R u121 Z2931 121),(R Z7462 u104 104),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z706,(R Z4008 u8 8),Z706,Z706⟩,⟨(R u85 Z1488 85),Z5107,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨(R u101 Z2311 101),(R Z6716 u6 6),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3158,Z7724,Z3158,Z3158⟩⟩,⟨⟨Z820,Z4272,Z820,Z820⟩,⟨(R u91 Z1585 91),Z5447,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2455,(R Z6917 u6 6),Z2455,Z2455⟩,Z3271⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3578,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R u71 Z1177 71) 85),Z4592,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨(R u37 Z1879 37),Z6017,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7343,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z3799,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1377 27),(R Z4854 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 (R u74 Z2158 74) 108),Z6494,(R u108 (R u74 Z2158 74) 108),(R u108 (R u74 Z2158 74) 108)⟩,⟨(R u57 Z2952 57),Z7641,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z728,Z4068,Z728,Z728⟩,⟨Z1514,(R Z5161 u56 56),Z1514,Z1514⟩,⟨(R Z2355 u38 38),Z6776,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3186,(R Z7747 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),Z4344,(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨Z1626,(R Z5604 u56 56),Z1626,Z1626⟩,⟨(R u57 Z2493 57),(R Z6940 u6 6),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3301⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3341,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1010 u18 18),Z4424,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨Z1653,(R Z5749 u56 56),Z1653,Z1653⟩,⟨(R u52 Z2597 52),(R Z6990 u6 6),(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨Z396,Z3633,Z396,Z396⟩,⟨(R (R Z1226 u8 8) u56 56),Z4664,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z1940 101),(R (R Z6072 u6 6) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2827 u56 56),Z7395,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z639,Z3861,Z639,Z639⟩,⟨(R u27 Z1399 27),(R Z4897 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2256 108),Z6552,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7676,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z780,Z4148,Z780,Z780⟩,⟨Z1537,Z5191,Z1537,Z1537⟩,⟨Z2394,Z6829,Z2394,Z2394⟩,⟨Z3209,(R Z7794 u99 99),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3456,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z4488,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R Z1733 u38 38),(R Z5828 u56 56),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2661 52),(R (R Z7011 u6 6) u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R u74 Z501 74),Z3690,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1243,Z4724,Z1243,Z1243⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6254,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2894,(R Z7445 u104 104),Z2894,Z2894⟩⟩,⟨⟨Z675,Z3886,Z675,Z675⟩,⟨Z1447,Z5079,Z1447,Z1447⟩,⟨(R u108 Z2272 108),(R Z6606 u104 104),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3112 57),(R Z7700 u99 99),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z807,Z4216,Z807,Z807⟩,⟨(R u27 Z1554 27),(R Z5323 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2433,(R Z6853 u99 99),Z2433,Z2433⟩,Z3251⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3548,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u82 Z1138 82),Z4552,(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u52 Z1821 52),(R Z5955 u6 6),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7298 u99 99),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3745,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1307,(R Z4802 u8 8),Z1307,Z1307⟩,⟨(R (R Z2141 u10 10) u44 44),(R Z6458 u99 99),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2936 121),(R Z7467 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z710 74),(R Z4024 u8 8),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1501,Z5131,Z1501,Z1501⟩,⟨(R u101 Z2320 101),(R (R Z6722 u6 6) u99 99),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3169,Z7731,Z3169,Z3169⟩⟩,⟨⟨Z824,Z4288,Z824,Z824⟩,⟨(R u91 Z1592 91),Z5462,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2462 108),(R (R Z6923 u6 6) u99 99),(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3280⟩⟩,⟨⟨⟨(R u71 Z334 71),Z3593,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨(R u71 Z1182 71),(R Z4608 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6041 u6 6),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2790,Z7351,Z2790,Z2790⟩⟩,⟨⟨(R u74 Z593 74),Z3814,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1381 91),(R Z4861 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u74 Z2162 74),(R Z6502 u104 104),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u57 Z2956 57),Z7646,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u71 Z752 71),Z4088,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1519,Z5169,Z1519,Z1519⟩,⟨Z2370,Z6783,Z2370,Z2370⟩,⟨Z3193,Z7760,Z3193,Z3193⟩⟩,⟨⟨(R u27 Z945 27),(R Z4355 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1631,Z5656,Z1631,Z1631⟩,⟨(R Z2537 u81 81),(R Z6945 u6 6),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3359,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1027 82),Z4440,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1657,Z5772,Z1657,Z1657⟩,⟨Z2606,(R Z6995 u6 6),Z2606,Z2606⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3641,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1231,(R Z4680 u56 56),Z1231,Z1231⟩,⟨(R u37 Z1959 37),(R Z6089 u6 6),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2837,Z7428,Z2837,Z2837⟩⟩,⟨⟨Z644,Z3866,Z644,Z644⟩,⟨(R u27 Z1403 27),Z4988,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2260 108),(R (R Z6570 u99 99) u104 104),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3052,Z7685,Z3052,Z3052⟩⟩,⟨⟨Z787,Z4164,Z787,Z787⟩,⟨Z1541,(R Z5218 u56 56),Z1541,Z1541⟩,⟨Z2406,Z6834,Z2406,Z2406⟩,⟨Z3225,(R Z7805 u104 104),Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3470,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z4504,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,⟨Z1752,(R Z5847 u56 56),Z1752,Z1752⟩,⟨(R (R u52 Z2670 52) u56 56),(R Z7022 u6 6),(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩⟩,⟨⟨(R u74 Z508 74),Z3696,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1247,(R (R Z4747 u8 8) u56 56),Z1247,Z1247⟩,⟨(R u57 Z2070 57),Z6310,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z2909 u104 104),Z7451,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z698 74),(R Z3976 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1470,Z5083,Z1470,Z1470⟩,⟨Z2276,(R Z6620 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3136 121),(R Z7706 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z811,Z4232,Z811,Z811⟩,⟨(R u27 Z1564 27),(R Z5404 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2438,(R Z6858 u104 104),Z2438,Z2438⟩,Z3260⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3564,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1148,Z4568,Z1148,Z1148⟩,⟨(R u52 Z1828 52),Z5982,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7305,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u91 Z557 91),Z3752,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4828 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z6464 u104 104),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u121 Z2943 121),Z7478,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4035 u8 8) u56 56),(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1505,Z5146,Z1505,Z1505⟩,⟨Z2341,(R Z6728 u6 6),Z2341,Z2341⟩,⟨Z3175,(R Z7736 u99 99),Z3175,Z3175⟩⟩,⟨⟨Z828,(R Z4300 u56 56),Z828,Z828⟩,⟨Z1606,(R Z5504 u56 56),Z1606,Z1606⟩,⟨(R u108 Z2468 108),(R Z6929 u6 6),(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3292⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),Z3598,(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u85 (R u71 Z1188 71) 85),Z4624,(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u101 Z1892 101),(R Z6054 u6 6),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2795,Z7356,Z2795,Z2795⟩⟩,⟨⟨(R u74 Z602 74),Z3823,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1385 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2193 u44 44),Z6529,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2976 121),(R (R Z7652 u99 99) u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z757,Z4104,Z757,Z757⟩,⟨Z1524,Z5175,Z1524,Z1524⟩,⟨Z2376,Z6788,Z2376,Z2376⟩,⟨Z3197,(R (R Z7770 u99 99) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u91 Z971 91),Z4372,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1640,Z5671,Z1640,Z1640⟩,⟨(R u52 Z2555 52),(R (R Z6974 u6 6) u104 104),(R u52 Z2555 52),(R u52 Z2555 52)⟩,Z3309⟩⟩⟩,⟨⟨⟨⟨Z88,Z3437,Z88,Z88⟩,⟨(R u85 Z1083 85),(R Z4456 u56 56),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5779 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z7000 u6 6),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩⟩,⟨⟨(R u65 Z447 65),Z3649,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1235,(R Z4693 u56 56),Z1235,Z1235⟩,⟨(R u37 Z1970 37),(R Z6093 u6 6),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2847,Z7433,Z2847,Z2847⟩⟩,⟨⟨Z660,Z3875,Z660,Z660⟩,⟨(R u91 Z1423 91),Z5057,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2264 108),(R Z6589 u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u108 Z3090 108),(R Z7689 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z796,Z4180,Z796,Z796⟩,⟨Z1545,Z5272,Z1545,Z1545⟩,⟨Z2418,(R Z6839 u99 99),Z2418,Z2418⟩,⟨Z3236,(R Z7810 u104 104),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3475,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1130 85),Z4520,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R Z1763 u66 66),(R Z5857 u56 56),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u37 Z2703 37),(R Z7028 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z512,Z3715,Z512,Z512⟩,⟨Z1252,(R Z4761 u8 8),Z1252,Z1252⟩,⟨(R u121 Z2109 121),(R Z6319 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2915 57),(R Z7456 u99 99),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z702 74),(R Z3992 u8 8),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u85 Z1481 85),Z5092,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u37 Z2291 37),(R Z6628 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3143 121),(R Z7711 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z816,Z4248,Z816,Z816⟩,⟨(R u27 Z1571 27),Z5432,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2445,Z6872,Z2445,Z2445⟩,Z3265⟩⟩,⟨⟨⟨Z293,Z3570,Z293,Z293⟩,⟨(R Z1173 u7 7),Z4584,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u52 Z1837 52),(R Z5998 u104 104),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2762,(R Z7335 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z570,Z3762,Z570,Z570⟩,⟨(R u27 Z1363 27),(R Z4837 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2154 108),Z6474,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u57 Z2948 57),Z7633,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z721,(R Z4048 u8 8),Z721,Z721⟩,⟨Z1510,Z5154,Z1510,Z1510⟩,⟨(R Z2350 u38 38),Z6767,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3181,(R Z7742 u104 104),Z3181,Z3181⟩⟩,⟨⟨(R u82 Z924 82),Z4320,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1617,Z5591,Z1617,Z1617⟩,⟨Z2477,(R Z6935 u6 6),Z2477,Z2477⟩,Z3296⟩⟩,⟨⟨⟨(R u71 Z381 71),Z3604,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨(R u71 Z1194 71),Z4640,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u101 Z1898 101),(R Z6062 u6 6),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2802,(R Z7367 u99 99),Z2802,Z2802⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),Z3835,(R u108 (R u74 Z606 74) 108),(R u108 (R u74 Z606 74) 108)⟩,⟨(R u91 Z1390 91),(R Z4884 u8 8),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2203 108),(R Z6533 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2980 121),(R Z7658 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u71 Z761 71),Z4116,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1528,Z5180,Z1528,Z1528⟩,⟨Z2380,Z6819,Z2380,Z2380⟩,⟨Z3201,(R (R Z7775 u99 99) u104 104),Z3201,Z3201⟩⟩,⟨⟨(R Z985 u81 81),Z4388,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1644,(R Z5713 u56 56),Z1644,Z1644⟩,⟨(R u82 Z2577 82),(R Z6980 u6 6),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3313⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z1007 52),Z4412,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨Z1650,(R Z5739 u56 56),Z1650,Z1650⟩,⟨(R Z2588 u116 116),(R Z6986 u6 6),(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z390,Z3619,Z390,Z390⟩,⟨Z1212,(R Z4657 u56 56),Z1212,Z1212⟩,⟨(R u101 Z1937 101),(R (R Z6068 u6 6) u99 99),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2817,(R Z7374 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u108 Z611 108),Z3858,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1396 27),(R (R Z4894 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2253 108),Z6545,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7665 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z773,Z4136,Z773,Z773⟩,⟨Z1534,(R Z5188 u56 56),Z1534,Z1534⟩,⟨Z2388,Z6826,Z2388,Z2388⟩,⟨Z3206,(R Z7788 u99 99),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3446,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4476,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5788,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2655 52),(R (R Z7007 u6 6) u99 99),(R u52 Z2655 52),(R u52 Z2655 52)⟩⟩,⟨⟨(R u74 Z495 74),Z3668,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1240,(R Z4712 u56 56),Z1240,Z1240⟩,⟨Z2016,Z6234,Z2016,Z2016⟩,⟨Z2858,Z7442,Z2858,Z2858⟩⟩,⟨⟨(R Z670 u69 69),Z3882,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1428 91),Z5072,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2269 108),(R Z6596 u99 99),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3106 57),Z7696,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4204,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1551,(R Z5303 u56 56),Z1551,Z1551⟩,⟨Z2430,(R (R Z6848 u99 99) u104 104),Z2430,Z2430⟩,⟨Z3245,Z7836,Z3245,Z3245⟩⟩⟩,⟨⟨⟨Z185,Z3545,Z185,Z185⟩,⟨Z1135,(R Z4540 u56 56),Z1135,Z1135⟩,⟨Z1791,(R Z5871 u56 56),Z1791,Z1791⟩,⟨(R u101 Z2729 101),Z7295,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z541 91),Z3724,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4779 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2138 u44 44),Z6454,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2932 121),(R Z7463 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z707,(R Z4012 u8 8),Z707,Z707⟩,⟨(R u85 Z1493 85),Z5108,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u101 Z2313 101),(R Z6719 u6 6),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3160,Z7725,Z3160,Z3160⟩⟩,⟨⟨Z821,Z4276,Z821,Z821⟩,⟨(R u91 Z1586 91),Z5452,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2458 u44 44),(R Z6920 u6 6),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3274⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3579,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u85 Z1178 85),Z4596,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1880 37),Z6019,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2778 u38 38),(R Z7344 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z590 u44 44),Z3810,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1378 91),(R (R Z4855 u8 8) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z6496,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2953 57),Z7642,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z747,Z4072,Z747,Z747⟩,⟨Z1515,Z5162,Z1515,Z1515⟩,⟨Z2365,Z6777,Z2365,Z2365⟩,⟨Z3187,Z7754,Z3187,Z3187⟩⟩,⟨⟨(R u82 (R (R Z934 u66 66) u81 81) 82),Z4348,(R u82 (R (R Z934 u66 66) u81 81) 82),(R u82 (R (R Z934 u66 66) u81 81) 82)⟩,⟨Z1628,Z5606,Z1628,Z1628⟩,⟨(R u57 Z2499 57),(R Z6941 u6 6),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3302⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3351,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1016 82),Z4428,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨Z1654,Z5760,Z1654,Z1654⟩,⟨(R u52 Z2600 52),(R Z6991 u6 6),(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z405 u104 104),Z3635,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4668,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z1941 101),(R Z6078 u6 6),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2829 u56 56),Z7424,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z640,Z3862,Z640,Z640⟩,⟨(R u27 Z1400 27),(R (R Z4898 u8 8) u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2257 108),Z6558,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7677,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z781,Z4152,Z781,Z781⟩,⟨Z1538,Z5192,Z1538,Z1538⟩,⟨Z2401,(R Z6830 u99 99),Z2401,Z2401⟩,⟨Z3210,(R Z7795 u99 99),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3463,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u85 Z1123 85),Z4492,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R Z1734 u38 38),Z5829,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2662 52),(R (R Z7013 u6 6) u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R u74 Z504 74),Z3691,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1244,Z4728,Z1244,Z1244⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6262 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2900,Z7447,Z2900,Z2900⟩⟩,⟨⟨Z681,Z3888,Z681,Z681⟩,⟨Z1450,Z5080,Z1450,Z1450⟩,⟨(R u108 Z2273 108),(R Z6610 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u57 Z3116 57),(R Z7702 u99 99),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z808,Z4220,Z808,Z808⟩,⟨(R u27 Z1558 27),(R Z5369 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2434,(R Z6854 u99 99),Z2434,Z2434⟩,Z3257⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3550,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u82 Z1139 82),Z4556,(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨Z1822,(R Z5956 u6 6),Z1822,Z1822⟩,⟨(R u101 Z2738 101),(R Z7299 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3746,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1330 u10 10),(R (R Z4809 u8 8) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z6459 u99 99),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2939 121),Z7474,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z711,(R Z4028 u8 8),Z711,Z711⟩,⟨Z1502,(R Z5134 u56 56),Z1502,Z1502⟩,⟨(R u101 Z2322 101),(R (R Z6723 u6 6) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3172,Z7732,Z3172,Z3172⟩⟩,⟨⟨Z825,Z4292,Z825,Z825⟩,⟨(R u91 Z1596 91),(R Z5469 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2464,(R (R Z6924 u6 6) u104 104),Z2464,Z2464⟩,Z3283⟩⟩,⟨⟨⟨(R u71 Z336 71),Z3594,(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1183,Z4612,Z1183,Z1183⟩,⟨(R u101 Z1889 101),(R Z6042 u6 6),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2791,Z7352,Z2791,Z2791⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z3816,(R u108 (R u74 Z595 74) 108),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1382 91),(R Z4863 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2170,(R Z6504 u104 104),Z2170,Z2170⟩,⟨(R u121 Z2973 121),Z7649,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z753,Z4092,Z753,Z753⟩,⟨Z1520,Z5171,Z1520,Z1520⟩,⟨Z2371,(R Z6784 u99 99),Z2371,Z2371⟩,⟨Z3194,Z7761,Z3194,Z3194⟩⟩,⟨⟨(R u27 Z954 27),(R Z4356 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1632,(R Z5659 u56 56),Z1632,Z1632⟩,⟨Z2541,(R Z6971 u6 6),Z2541,Z2541⟩,Z3306⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3432,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z1029 82),Z4444,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1658,Z5773,Z1658,Z1658⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6996 u6 6),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3642,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1232,Z4684,Z1232,Z1232⟩,⟨(R u37 Z1960 37),(R Z6090 u6 6),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2839,Z7429,Z2839,Z2839⟩⟩,⟨⟨Z647,Z3868,Z647,Z647⟩,⟨(R u27 Z1404 27),(R Z5017 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2261 108),(R (R Z6572 u99 99) u104 104),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u52 Z3063 52),Z7686,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨Z789,Z4168,Z789,Z789⟩,⟨Z1542,Z5237,Z1542,Z1542⟩,⟨Z2409,Z6836,Z2409,Z2409⟩,⟨Z3232,(R Z7806 u104 104),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3471,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u85 (R u82 Z1127 82) 85),Z4508,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R Z1760 u66 66),(R Z5848 u56 56),(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R (R u52 Z2672 52) u56 56),(R Z7024 u6 6),(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z3707,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1248,(R Z4752 u8 8),Z1248,Z1248⟩,⟨(R u121 Z2093 121),(R Z6316 u99 99),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7452,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z699,(R Z3980 u8 8),Z699,Z699⟩,⟨(R Z1473 u21 21),(R Z5084 u56 56),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u37 Z2278 37),(R Z6622 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3137 121),(R Z7707 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z812,Z4236,Z812,Z812⟩,⟨(R u27 Z1565 27),(R Z5408 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2439,(R Z6860 u104 104),Z2439,Z2439⟩,Z3262⟩⟩,⟨⟨⟨Z287,Z3566,Z287,Z287⟩,⟨Z1157,Z4572,Z1157,Z1157⟩,⟨(R u52 Z1830 52),(R Z5994 u99 99),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7332,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u91 Z558 91),Z3756,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4829 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2148,Z6469,Z2148,Z2148⟩,⟨(R u121 Z2945 121),Z7481,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4036 u8 8) u56 56),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z1506,Z5151,Z1506,Z1506⟩,⟨Z2342,(R Z6729 u6 6),Z2342,Z2342⟩,⟨Z3178,(R Z7738 u99 99),Z3178,Z3178⟩⟩,⟨⟨Z829,Z4304,Z829,Z829⟩,⟨Z1608,Z5529,Z1608,Z1608⟩,⟨Z2471,(R Z6930 u6 6),Z2471,Z2471⟩,Z3293⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),Z3599,(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u85 Z1189 85),Z4628,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u101 Z1894 101),(R Z6056 u6 6),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2797,Z7359,Z2797,Z2797⟩⟩,⟨⟨(R u74 Z603 74),Z3824,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1387 91),(R Z4878 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2194 u44 44),Z6530,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2977 121),(R Z7654 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u71 Z758 71),(R Z4107 u56 56),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1525,Z5177,Z1525,Z1525⟩,⟨Z2377,Z6790,Z2377,Z2377⟩,⟨Z3198,(R (R Z7771 u99 99) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u91 Z979 91),Z4376,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1641,(R Z5689 u56 56),Z1641,Z1641⟩,⟨(R Z2566 u18 18),(R Z6976 u6 6),(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3310⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3439,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4460,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5782,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2646 u99 99),(R (R (R Z7001 u6 6) u99 99) u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩⟩,⟨⟨(R u74 Z486 74),Z3661,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1236,(R Z4696 u56 56),Z1236,Z1236⟩,⟨(R u37 Z1972 37),(R Z6094 u6 6),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,Z7434,Z2850,Z2850⟩⟩,⟨⟨(R Z665 u69 69),Z3876,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1424 91),Z5065,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2265 108),(R Z6590 u99 99),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u108 Z3094 108),Z7691,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R Z798 u8 8),Z4184,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1546,Z5276,Z1546,Z1546⟩,⟨Z2420,(R Z6840 u104 104),Z2420,Z2420⟩,⟨Z3237,(R Z7811 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z172,Z3512,Z172,Z172⟩,⟨(R u85 Z1131 85),Z4524,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z1773,(R Z5863 u56 56),Z1773,Z1773⟩,⟨(R u37 Z2706 37),(R Z7029 u6 6),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3716,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1253,(R Z4762 u8 8),Z1253,Z1253⟩,⟨Z2112,(R Z6320 u104 104),Z2112,Z2112⟩,⟨(R u57 Z2917 57),(R Z7458 u99 99),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u74 Z703 74),(R Z3996 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u85 Z1482 85),Z5095,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u101 Z2304 101),Z6656,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3144 121),Z7720,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z817,Z4252,Z817,Z817⟩,⟨(R u27 Z1572 27),Z5436,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2449,Z6875,Z2449,Z2449⟩,Z3267⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z3572,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R Z1174 u7 7) u21 21),Z4585,(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨(R u108 Z1859 108),(R Z5999 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2771,Z7337,Z2771,Z2771⟩⟩,⟨⟨Z582,Z3763,Z582,Z582⟩,⟨(R u27 Z1365 27),(R Z4844 u8 8),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2155 108),Z6482,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2949 57),(R Z7634 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z724,Z4052,Z724,Z724⟩,⟨Z1511,Z5155,Z1511,Z1511⟩,⟨(R Z2351 u38 38),Z6768,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3182,(R Z7743 u104 104),Z3182,Z3182⟩⟩,⟨⟨(R u82 Z927 82),Z4324,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1620,Z5596,Z1620,Z1620⟩,⟨(R u108 Z2480 108),(R Z6936 u6 6),(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3297⟩⟩,⟨⟨⟨(R u71 Z382 71),Z3613,(R u71 Z382 71),(R u71 Z382 71)⟩,⟨Z1201,Z4644,Z1201,Z1201⟩,⟨(R u101 Z1899 101),(R Z6064 u6 6),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2803,(R Z7368 u99 99),Z2803,Z2803⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z3837,(R u108 (R u74 Z607 74) 108),(R u108 (R u74 Z607 74) 108)⟩,⟨(R u91 Z1391 91),(R (R Z4885 u8 8) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2222 u99 99),(R Z6534 u99 99),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2981 121),(R Z7659 u99 99),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u71 Z764 71),Z4120,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1529,Z5181,Z1529,Z1529⟩,⟨Z2381,(R Z6820 u99 99),Z2381,Z2381⟩,⟨Z3202,(R Z7782 u99 99),Z3202,Z3202⟩⟩,⟨⟨Z989,Z4396,Z989,Z989⟩,⟨Z1645,Z5715,Z1645,Z1645⟩,⟨Z2584,(R Z6981 u6 6),Z2584,Z2584⟩,Z3314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z1008 52),Z4416,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1651,(R Z5747 u56 56),Z1651,Z1651⟩,⟨Z2594,(R Z6987 u6 6),Z2594,Z2594⟩⟩,⟨⟨Z391,Z3620,Z391,Z391⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4659 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z1938 101),(R (R Z6070 u6 6) u104 104),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2819,(R Z7375 u104 104),Z2819,Z2819⟩⟩,⟨⟨Z618,Z3859,Z618,Z618⟩,⟨(R u27 Z1397 27),(R Z4895 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2254 108),Z6546,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7666 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z777,Z4140,Z777,Z777⟩,⟨Z1535,(R Z5189 u56 56),Z1535,Z1535⟩,⟨Z2389,Z6827,Z2389,Z2389⟩,⟨Z3207,(R Z7789 u99 99),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3447,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,Z4480,Z1095,Z1095⟩,⟨Z1712,(R Z5798 u56 56),Z1712,Z1712⟩,⟨(R u52 Z2656 52),(R (R Z7008 u6 6) u99 99),(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u74 Z497 74),Z3670,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1241,(R Z4716 u56 56),Z1241,Z1241⟩,⟨(R (R Z2032 u38 38) u56 56),Z6236,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2887,Z7443,Z2887,Z2887⟩⟩,⟨⟨Z671,Z3883,Z671,Z671⟩,⟨(R u91 Z1429 91),Z5075,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2270 108),(R Z6598 u99 99),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u57 Z3110 57),(R (R Z7697 u99 99) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z805,Z4208,Z805,Z805⟩,⟨Z1552,Z5304,Z1552,Z1552⟩,⟨Z2431,(R Z6850 u99 99),Z2431,Z2431⟩,⟨Z3246,Z7840,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z186,Z3546,Z186,Z186⟩,⟨Z1136,Z4544,Z1136,Z1136⟩,⟨Z1818,(R Z5953 u6 6),Z1818,Z1818⟩,⟨(R u101 Z2732 101),Z7296,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z544 91),Z3742,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4789 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2139 u10 10) u44 44),Z6456,(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R u121 Z2934 121),(R Z7465 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4016 u8 8),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1496,Z5120,Z1496,Z1496⟩,⟨(R u101 Z2316 101),(R Z6720 u6 6),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3161,Z7726,Z3161,Z3161⟩⟩,⟨⟨Z822,Z4280,Z822,Z822⟩,⟨(R u91 Z1590 91),Z5457,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2460 u44 44),(R Z6921 u6 6),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3276⟩⟩,⟨⟨⟨(R u71 Z331 71),Z3589,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1180 71),Z4600,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨(R u37 Z1881 37),Z6023,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7345 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z3811,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u91 Z1379 91),(R Z4856 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2160,(R Z6498 u99 99),Z2160,Z2160⟩,⟨(R u57 Z2954 57),(R Z7643 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R Z749 u7 7),Z4080,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1516,Z5165,Z1516,Z1516⟩,⟨Z2367,Z6781,Z2367,Z2367⟩,⟨Z3188,Z7756,Z3188,Z3188⟩⟩,⟨⟨Z936,Z4352,Z936,Z936⟩,⟨Z1629,Z5616,Z1629,Z1629⟩,⟨(R u121 Z2516 121),(R Z6943 u6 6),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3303⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1018 82),Z4432,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1655,Z5767,Z1655,Z1655⟩,⟨(R u52 Z2601 52),(R (R Z6992 u6 6) u99 99),(R u52 Z2601 52),(R u52 Z2601 52)⟩⟩,⟨⟨Z406,Z3637,Z406,Z406⟩,⟨Z1229,Z4672,Z1229,Z1229⟩,⟨(R Z1957 u104 104),(R Z6080 u6 6),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2831 u56 56),(R Z7425 u99 99),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z642,Z3863,Z642,Z642⟩,⟨(R u27 Z1401 27),(R (R Z4899 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2258 108),Z6561,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7680,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z783,Z4156,Z783,Z783⟩,⟨Z1539,Z5203,Z1539,Z1539⟩,⟨Z2403,(R Z6831 u104 104),Z2403,Z2403⟩,⟨Z3211,(R Z7796 u99 99),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z141,Z3465,Z141,Z141⟩,⟨(R u85 Z1124 85),Z4496,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R Z1735 u38 38),(R Z5839 u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2663 52),(R (R Z7014 u6 6) u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z3692,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1245,Z4732,Z1245,Z1245⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6264 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R (R Z2906 u104 104) u116 116),Z7448,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨Z687,Z3891,Z687,Z687⟩,⟨Z1457,Z5081,Z1457,Z1457⟩,⟨(R u108 Z2274 108),(R Z6612 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u57 Z3118 57),(R Z7703 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z809,Z4224,Z809,Z809⟩,⟨(R u27 Z1559 27),(R Z5378 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2435,(R Z6855 u99 99),Z2435,Z2435⟩,Z3258⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3551,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u82 Z1140 82),Z4560,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u52 Z1824 52),Z5968,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2740 101),Z7301,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3747,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4826 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u108 Z2144 108),(R Z6460 u99 99),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2940 121),Z7476,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z712,(R Z4032 u8 8),Z712,Z712⟩,⟨Z1503,Z5141,Z1503,Z1503⟩,⟨Z2329,(R Z6725 u6 6),Z2329,Z2329⟩,⟨Z3173,(R (R Z7733 u99 99) u104 104),Z3173,Z3173⟩⟩,⟨⟨Z826,Z4296,Z826,Z826⟩,⟨(R u91 Z1597 91),(R Z5490 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2465,(R Z6926 u6 6),Z2465,Z2465⟩,(R Z3288 u56 56)⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),Z3595,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u71 Z1184 71),Z4616,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u101 Z1890 101),(R Z6043 u6 6),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2792,(R Z7353 u99 99),Z2792,Z2792⟩⟩,⟨⟨(R u108 Z598 108),Z3817,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1383 91),(R (R Z4864 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2181,Z6521,Z2181,Z2181⟩,⟨(R u121 Z2974 121),Z7650,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z754,Z4096,Z754,Z754⟩,⟨Z1521,Z5172,Z1521,Z1521⟩,⟨Z2373,(R Z6785 u104 104),Z2373,Z2373⟩,⟨Z3195,Z7766,Z3195,Z3195⟩⟩,⟨⟨(R u91 Z967 91),Z4360,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1635,Z5661,Z1635,Z1635⟩,⟨(R u52 Z2544 52),(R Z6972 u6 6),(R u52 Z2544 52),(R u52 Z2544 52)⟩,Z3307⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z3433,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R Z1040 u116 116),Z4448,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1659,(R Z5775 u56 56),Z1659,Z1659⟩,⟨(R Z2642 u116 116),(R Z6998 u6 6),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3644,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1233,Z4688,Z1233,Z1233⟩,⟨(R u37 Z1961 37),(R Z6091 u6 6),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2840,Z7431,Z2840,Z2840⟩⟩,⟨⟨Z654,Z3873,Z654,Z654⟩,⟨(R u91 Z1421 91),Z5020,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2262 108),(R Z6578 u99 99),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u52 Z3070 52),Z7687,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z790,Z4172,Z790,Z790⟩,⟨Z1543,Z5263,Z1543,Z1543⟩,⟨Z2414,Z6837,Z2414,Z2414⟩,⟨Z3233,(R Z7807 u104 104),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3472,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z4512,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨(R Z1761 u66 66),(R Z5849 u56 56),(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R (R u52 Z2673 52) u56 56),(R Z7025 u6 6),(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z3708,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1250,(R Z4757 u8 8),Z1250,Z1250⟩,⟨(R u121 Z2096 121),(R Z6317 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2911 u104 104) u116 116),(R (R Z7453 u99 99) u104 104),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z700,(R Z3984 u8 8),Z700,Z700⟩,⟨(R u85 Z1475 85),Z5085,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u37 Z2285 37),(R Z6624 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3138 121),(R Z7709 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z813,(R Z4240 u56 56),Z813,Z813⟩,⟨(R u27 Z1566 27),(R Z5412 u56 56),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2443,(R Z6861 u104 104),Z2443,Z2443⟩,Z3263⟩⟩,⟨⟨⟨Z288,Z3568,Z288,Z288⟩,⟨(R (R Z1169 u7 7) u21 21),(R Z4576 u56 56),(R (R Z1169 u7 7) u21 21),(R (R Z1169 u7 7) u21 21)⟩,⟨Z1831,(R Z5995 u99 99),Z1831,Z1831⟩,⟨Z2753,Z7333,Z2753,Z2753⟩⟩,⟨⟨Z560,Z3758,Z560,Z560⟩,⟨(R u82 Z1351 82),(R (R Z4834 u8 8) u56 56),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u74 Z2150 74),Z6470,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2946,Z7482,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z716 74),(R Z4040 u8 8),(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1507,Z5152,Z1507,Z1507⟩,⟨Z2345,(R Z6730 u6 6),Z2345,Z2345⟩,⟨Z3179,(R Z7739 u99 99),Z3179,Z3179⟩⟩,⟨⟨(R u82 Z920 82),Z4308,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1614,Z5550,Z1614,Z1614⟩,⟨(R u108 Z2473 108),(R Z6931 u6 6),(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3294⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),Z3602,(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u85 (R u71 Z1190 71) 85),Z4632,(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u101 Z1895 101),(R Z6058 u6 6),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2800,(R (R Z7362 u99 99) u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u108 (R u74 Z604 74) 108),Z3830,(R u108 (R u74 Z604 74) 108),(R u108 (R u74 Z604 74) 108)⟩,⟨(R u91 Z1388 91),(R (R Z4879 u8 8) u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2195 u44 44),Z6531,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7655 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u71 Z759 71),(R Z4108 u56 56),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1526,Z5178,Z1526,Z1526⟩,⟨Z2378,Z6791,Z2378,Z2378⟩,⟨Z3199,(R (R Z7773 u99 99) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u91 Z980 91),Z4380,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1642,Z5691,Z1642,Z1642⟩,⟨Z2573,(R Z6977 u6 6),Z2573,Z2573⟩,Z3311⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z3441,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),Z4464,(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5783 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2649 52),(R (R Z7003 u6 6) u99 99),(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u74 Z488 74),Z3663,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1237,Z4700,Z1237,Z1237⟩,⟨(R u101 Z1998 101),(R Z6095 u6 6),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2853,(R Z7435 u99 99),Z2853,Z2853⟩⟩,⟨⟨(R Z666 u69 69),Z3879,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1425 91),Z5066,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2266 108),(R Z6591 u99 99),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u108 Z3097 108),Z7692,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z799 u8 8),Z4188,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1548,Z5280,Z1548,Z1548⟩,⟨Z2427,Z6842,Z2427,Z2427⟩,⟨Z3239,(R Z7815 u104 104),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z175,Z3538,Z175,Z175⟩,⟨(R u82 Z1132 82),Z4528,(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1786,(R Z5865 u56 56),Z1786,Z1786⟩,⟨(R u37 Z2708 37),(R Z7030 u6 6),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3718,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4764 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,Z6332,Z2117,Z2117⟩,⟨(R u57 Z2924 57),(R Z7459 u99 99),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4000 u8 8),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1483,(R Z5098 u56 56),Z1483,Z1483⟩,⟨(R u101 Z2307 101),Z6688,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3150 121),Z7721,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z818,Z4256,Z818,Z818⟩,⟨(R u91 Z1580 91),Z5441,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2450,Z6876,Z2450,Z2450⟩,Z3268⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3574,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u85 Z1175 85),Z4587,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z6000 u104 104),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7338,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z3783,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨(R u27 Z1369 27),(R Z4849 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u108 (R u74 Z2156 74) 108),Z6490,(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2950 57),(R Z7635 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z725,Z4056,Z725,Z725⟩,⟨Z1512,Z5156,Z1512,Z1512⟩,⟨(R Z2353 u38 38),(R Z6770 u99 99),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3183,(R Z7745 u104 104),Z3183,Z3183⟩⟩,⟨⟨(R u82 (R (R Z930 u66 66) u81 81) 82),Z4328,(R u82 (R (R Z930 u66 66) u81 81) 82),(R u82 (R (R Z930 u66 66) u81 81) 82)⟩,⟨Z1621,Z5601,Z1621,Z1621⟩,⟨(R Z2485 u104 104),(R (R Z6937 u6 6) u99 99),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3298⟩⟩,⟨⟨⟨(R u71 Z384 71),Z3614,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1202,Z4648,Z1202,Z1202⟩,⟨(R u101 Z1901 101),(R (R Z6065 u6 6) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2804,(R Z7369 u99 99),Z2804,Z2804⟩⟩,⟨⟨Z608,Z3840,Z608,Z608⟩,⟨(R u91 Z1392 91),(R Z4886 u8 8),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2250 108),(R Z6536 u99 99),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 Z2982 121),(R Z7661 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u71 Z765 71),Z4124,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1530,(R Z5183 u56 56),Z1530,Z1530⟩,⟨Z2382,(R Z6821 u104 104),Z2382,Z2382⟩,⟨Z3203,(R Z7784 u99 99),Z3203,Z3203⟩⟩,⟨⟨Z995,Z4400,Z995,Z995⟩,⟨Z1646,Z5716,Z1646,Z1646⟩,⟨(R u82 Z2585 82),(R Z6982 u6 6),(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3315⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36692 ok36692)
