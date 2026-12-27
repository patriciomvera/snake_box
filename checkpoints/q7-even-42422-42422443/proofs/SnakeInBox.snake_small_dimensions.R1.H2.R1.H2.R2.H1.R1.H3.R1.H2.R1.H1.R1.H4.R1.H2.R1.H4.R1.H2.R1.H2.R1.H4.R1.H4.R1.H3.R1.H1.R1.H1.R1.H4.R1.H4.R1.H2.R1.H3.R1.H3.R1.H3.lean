import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s21971 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 86871083188254) (lf 57349) (lf 57349)) (node (lf 12416524425) (lf 7674692289463813898254) (lf 12416524425) (lf 12416524425)) (lf 14027448519) (lf 3244315)) (node (node (lf 221195) (lf 882803942382665736) (lf 221195) (lf 221195)) (lf 483379) (lf 6510305367) (lf 3391845)) (node (node (lf 10671562903) (lf 1062937480237834272) (lf 10671562903) (lf 10671562903)) (lf 95507501207548606221221916) (lf 68727060930605) (lf 878304192388087836)) (node (node (lf 86440483642843358226989070) (lf 6936768480020026228744) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (lf 7822338331541218279556) (lf 16846119099) (lf 1135014320964337722))) (node (node (node (lf 106501) (lf 109960827371592) (lf 106501) (lf 106501)) (node (lf 1450157) (lf 7305703371390492999706) (lf 1450157) (lf 1450157)) (lf 114912791167120) (lf 3211569)) (node (node (lf 87420906365063) (lf 792710508217499660) (lf 87420906365063) (lf 87420906365063)) (lf 1515671) (lf 1876069) (lf 3391859)) (node (node (lf 10268893321) (lf 1062946277069520944) (lf 10268893321) (lf 10268893321)) (lf 9298023808194401632412) (lf 139653413453998) (lf 1144021518340046878)) (node (node (lf 53330676293663) (lf 7231763265011608305676) (lf 53330676293663) (lf 53330676293663)) (lf 40136939708425) (lf 16980484285) (lf 1144024269602144328))) (node (node (node (lf 4764852231) (lf 837755299040804892) (lf 4764852231) (lf 4764852231)) (node (lf 11879702671) (lf 7674638256163890004000) (lf 11879702671) (lf 11879702671)) (lf 12618104419007622332438) (lf 3350935)) (node (node (lf 114908697059465) (lf 806241099852414990) (lf 114908697059465) (lf 114908697059465)) (lf 3825541145) (lf 1876165) (lf 3359103)) (node (node (lf 837756402579759250) (lf 1062963873282097232) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819226783) (lf 8121131061) (lf 963877534184423468)) (node (node (lf 864779649745649808) (lf 7231916387398939181068) (lf 864779649745649808) (lf 864779649745649808)) (lf 14027399305) (lf 2080960) (lf 126456924340326))) (node (node (node (lf 9740205152082650513412) (lf 837768493180338228) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416605737) (lf 7305793455477668479024) (lf 35737416605737) (lf 35737416605737)) (lf 745499) (lf 3260747)) (node (node (lf 1204243) (lf 882803943590625306) (lf 1204243) (lf 1204243)) (lf 16845856923) (lf 15503794345) (lf 125357412974692)) (node (node (lf 88521223397517) (lf 7305550239107557474312) (lf 88521223397517) (lf 88521223397517)) (lf 12953559201) (lf 2089207) (lf 900827139937992756)) (node (node (lf 6912532515) (lf 6936669404126758780942) (lf 6912532515) (lf 6912532515)) (lf 14027432133) (lf 3244301) (lf 711654512695427100)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94567664451628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11879653513) (lf 8707745986390446866446) (lf 11879653513) (lf 11879653513)) (lf 13893165199) (lf 3473695)) (node (node (lf 1206988891270258698) (lf 936847137911209992) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 1532083) (lf 6510272543) (lf 3457383)) (node (node (lf 14429642899) (lf 846773490995847216) (lf 14429642899) (lf 14429642899)) (lf 106115557187757) (lf 13429788193594314358828) (lf 107212853477404)) (node (node (lf 88521357582479) (lf 8707655911099364409352) (lf 88521357582479) (lf 88521357582479)) (lf 98531217821735768226848834) (lf 1711436586065756220) (lf 107215269396544))) (node (node (node (lf 1122437) (lf 9664659552) (lf 1122437) (lf 1122437)) (node (lf 1941677) (lf 7305757414586021543962) (lf 1941677) (lf 1941677)) (lf 14430150867) (lf 3391797)) (node (node (lf 96217938911367) (lf 882782500765073420) (lf 96217938911367) (lf 96217938911367)) (lf 1466519) (lf 1603345246266892386) (lf 3408249)) (node (node (lf 12416393353) (lf 936852084572684348) (lf 12416393353) (lf 12416393353)) (lf 8523358271) (lf 202317723467824) (lf 878304193193394216)) (node (node (lf 10625612834976808796184) (lf 5903651734897633214476) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 13490512069) (lf 16980549821) (lf 1135023667417153620))) (node (node (node (lf 11208302727) (lf 7895981169550786134046) (lf 11208302727) (lf 11208302727)) (node (lf 1433767) (lf 7674692299359418548256) (lf 1433767) (lf 1433767)) (lf 1108003719927611542) (lf 3547567)) (node (node (lf 97316510998665) (lf 1112496869630050318) (lf 97316510998665) (lf 97316510998665)) (lf 12416622761) (lf 1892455) (lf 3539327)) (node (node (lf 981886983952621714) (lf 5903588682303826657288) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356260913) (lf 7852564533) (lf 107213927350316)) (node (node (lf 12148121769) (lf 7231970430594467725324) (lf 12148121769) (lf 12148121769)) (lf 745551) (lf 3227907) (lf 138551552344176))) (node (node (node (lf 110510650499207) (lf 806221308240166920) (lf 110510650499207) (lf 110510650499207)) (node (lf 11216124835161333678124) (lf 8707755012281399296048) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 14698569883) (lf 3244369)) (node (node (lf 10403111059) (lf 936847139119169562) (lf 10403111059) (lf 10403111059)) (lf 35738222026797) (lf 126459139653800) (lf 13087408248)) (node (node (lf 12684861595) (lf 6493947543058389352456) (lf 12684861595) (lf 12684861595)) (lf 565315) (lf 1693419988264583224) (lf 1035935128759353396)) (node (node (lf 1035923583082487942) (lf 6493974567954688507918) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 15906480325) (lf 3162383) (lf 864776900026302492)))) (node (node (node (node (lf 1204359) (lf 98965710962740) (lf 1204359) (lf 1204359)) (node (lf 1425580) (lf 6493974574551758274586) (lf 1425580) (lf 1425580)) (lf 12396716473473078771784) (lf 3326241)) (node (node (lf 918828891648401540) (lf 806222408020246540) (lf 918828891648401540) (lf 918828891648401540)) (lf 12685090997) (lf 12913288357932333383710) (lf 3260781)) (node (node (lf 7895918115861830975622) (lf 882803945067020336) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 139100906021021) (lf 130307430383788) (lf 1135014318951071772)) (node (node (lf 720663361889681550) (lf 8707709954294892953608) (lf 720663361889681550) (lf 720663361889681550)) (lf 127008023060679) (lf 2072827) (lf 1144021520621748288))) (node (node (node (lf 1613957) (lf 7379409283991684235292) (lf 1613957) (lf 1613957)) (node (lf 11879686285) (lf 7674728324857902694426) (lf 11879686285) (lf 11879686285)) (lf 1744981) (lf 3424567)) (node (node (lf 927837191354318991) (lf 936825693676134412) (lf 927837191354318991) (lf 927837191354318991)) (lf 9076653869361316282518) (lf 15369789637) (lf 3506553)) (node (node (lf 85231410240267290920763402) (lf 936856486645727300) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 8523341871) (lf 2007251) (lf 107213658914856)) (node (node (lf 88521357631633) (lf 7674539165976971395084) (lf 88521357631633) (lf 88521357631633)) (lf 13490512009) (lf 2089211) (lf 13087146080))) (node (node (node (lf 13355835527) (lf 86868935573534) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 8707745996286051516448) (lf 11745419407) (lf 11745419407)) (lf 14363033800) (lf 3342661)) (node (node (lf 97317584773257) (lf 1112503466699915278) (lf 97317584773257) (lf 97317584773257)) (lf 12416524441) (lf 1892551) (lf 107213927612460)) (node (node (lf 33537319477275) (lf 7305541231908302716936) (lf 33537319477275) (lf 33537319477275)) (lf 11806208975238779568176) (lf 16443547861) (lf 878300895061114926)) (node (node (lf 15369412781) (lf 7305793435686459179020) (lf 15369412781) (lf 15369412781)) (lf 12175328519692063621130) (lf 3547567) (lf 702645114417414168))) (node (node (node (lf 6198790635083801870468) (lf 1112467182413004808) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 106114751783057) (lf 8707746011679214305340) (lf 106114751783057) (lf 106114751783057)) (lf 16980287645) (lf 3424599)) (node (node (lf 3557007385) (lf 792721503333777440) (lf 3557007385) (lf 3557007385)) (lf 33539064504349) (lf 7315742819) (lf 878300893584719896)) (node (node (lf 846764701413228684) (lf 7674539163777948139528) (lf 846764701413228684) (lf 846764701413228684)) (lf 1728707) (lf 8389615707) (lf 878307492936286266)) (node (node (lf 1333096279248805926) (lf 8707583856803861233678) (lf 1333096279248805926) (lf 1333096279248805926)) (lf 15906480269) (lf 3293455) (lf 1134992877669023772)))) (node (node (node (node (lf 1089541) (lf 105562780729408) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 7674566195271317061658) (lf 33538393350157) (lf 33538393350157)) (lf 114912791199944) (lf 3408169)) (node (node (lf 9961593097067773902854) (lf 720652914179440652) (lf 9961593097067773902854) (lf 9961593097067773902854)) (lf 516135) (lf 193520556703776) (lf 3441009)) (node (node (lf 3825475609) (lf 936847140595564592) (lf 3825475609) (lf 3825475609)) (lf 106115557073053) (lf 17047535822) (lf 107212987695134)) (node (node (lf 855771350710796430) (lf 8707754990291166740488) (lf 855771350710796430) (lf 855771350710796430)) (lf 8486466154191170060422) (lf 16980549869) (lf 1035937878545055816))) (node (node (node (lf 2617319431) (lf 9297915703657241051164) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 8707800036183045177370) (lf 1433647) (lf 1433647)) (lf 14295916741) (lf 3178813)) (node (node (lf 97316511015053) (lf 1062947927746248716) (lf 97316511015053) (lf 97316511015053)) (lf 3825639449) (lf 15906676933) (lf 3391869)) (node (node (lf 85232590957989897410068490) (lf 936857586157355078) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 17114341567) (lf 2007157) (lf 878300894926897196)) (node (node (lf 106113677893777) (lf 7305631306099873546252) (lf 106113677893777) (lf 106113677893777)) (lf 1646789) (lf 2081020) (lf 1035953271707844708))) (node (node (node (lf 1122313) (lf 7379562415175108132908) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 7231970450385677025328) (lf 62125695688749) (lf 62125695688749)) (lf 14228717720) (lf 3342663)) (node (node (lf 7674638247921714299016) (lf 1112477079225761818) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12819341499) (lf 15504007335) (lf 107215269789760)) (node (node (lf 2214830093) (lf 5903597689503081414664) (lf 2214830093) (lf 2214830093)) (lf 12953575585) (lf 991351) (lf 107214061436974)) (node (node (lf 125356406538372) (lf 8707754992490189996044) (lf 125356406538372) (lf 125356406538372)) (lf 1695939) (lf 3227913) (lf 83572548173848))) (node (node (node (lf 7379454317793767399558) (lf 792708304630841352) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 864788446912544936) (lf 7674737355146901635140) (lf 864788446912544936) (lf 864788446912544936)) (lf 138553096568988) (lf 3440993)) (node (node (lf 10182981046451145162756) (lf 936836688792412192) (lf 10182981046451145162756) (lf 10182981046451145162756)) (lf 35738221977645) (lf 62129722712109) (lf 107212585173016)) (node (node (lf 2214846479) (lf 7231844327605877866504) (lf 2214846479) (lf 2214846479)) (lf 11953868501719538221060) (lf 17114833147) (lf 1026927929907249210)) (node (node (lf 97318121824393) (lf 7674638246268285353998) (lf 97318121824393) (lf 97318121824393)) (lf 5436465167) (lf 3424537) (lf 864777999537930270))))) (node (node (node (node (node (lf 155653) (lf 86871083253790) (lf 155653) (lf 155653)) (node (lf 1515689) (lf 8707709957593427836942) (lf 1515689) (lf 1515689)) (lf 1712335) (lf 3277083)) (node (node (lf 1155085) (lf 1112496869227397128) (lf 1155085) (lf 1155085)) (lf 417827) (lf 6510305311) (lf 3457381)) (node (node (lf 10268893319) (lf 1062947929088426016) (lf 10268893319) (lf 10268893319)) (lf 95509714830349899919622172) (lf 68726792429613) (lf 878307490923020316)) (node (node (lf 88521357615255) (lf 7231916385199915925512) (lf 88521357615255) (lf 88521357615255)) (lf 8412634141899923931268) (lf 2072701) (lf 1144021520219095098))) (node (node (node (lf 4630618117) (lf 109960827437128) (lf 4630618117) (lf 4630618117)) (node (lf 11879686285) (lf 7674638252865355120666) (lf 11879686285) (lf 11879686285)) (lf 114912656949392) (lf 3309873)) (node (node (lf 96216999387271) (lf 1112485874379390988) (lf 96216999387271) (lf 96216999387271)) (lf 2023609) (lf 59930162520133) (lf 3539315)) (node (node (lf 101715631349897) (lf 1112518862144634928) (lf 101715631349897) (lf 101715631349897)) (lf 4362592315) (lf 62129722499121) (lf 878296496611885096)) (node (node (lf 53328528777241) (lf 7305550241306580729868) (lf 53328528777241) (lf 53328528777241)) (lf 44535120453641) (lf 2072765) (lf 116561319559252))) (node (node (node (lf 4765048839) (lf 864776896805077020) (lf 4765048839) (lf 4765048839)) (node (lf 1450159) (lf 8707655924293503942688) (lf 1450159) (lf 1450159)) (lf 14430134471) (lf 3375425)) (node (node (lf 97317584773263) (lf 1112485874513608718) (lf 97317584773263) (lf 97317584773263)) (lf 8120639529) (lf 134706081079493) (lf 3383707)) (node (node (lf 981871590655615122) (lf 1112518864292118608) (lf 981871590655615122) (lf 981871590655615122)) (lf 17114325167) (lf 8389566565) (lf 107213927219244)) (node (node (lf 864779649745617040) (lf 7305703363693911605260) (lf 864779649745617040) (lf 864779649745617040)) (lf 14027399305) (lf 2064576) (lf 126456924405862))) (node (node (node (lf 9740205152083657170950) (lf 864790090944610356) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62125695672361) (lf 7674728336952530599984) (lf 62125695672361) (lf 62125695672361)) (lf 1794259) (lf 3342667)) (node (node (lf 221203) (lf 1112496870435356698) (lf 221203) (lf 221203)) (lf 9224227824150620029082) (lf 15369576617) (lf 126456924602470)) (node (node (lf 103914654638235) (lf 7674485120582419595272) (lf 103914654638235) (lf 103914654638235)) (lf 12953526433) (lf 2023655) (lf 954870335466537012)) (node (node (lf 6912598055) (lf 7231817309306648477710) (lf 6912598055) (lf 6912598055)) (lf 1712333) (lf 3260685) (lf 756690508969213980)))) (node (node (node (node (lf 1106053) (lf 94567664582700) (lf 1106053) (lf 1106053)) (node (lf 12416524425) (lf 7674737325460087685134) (lf 12416524425) (lf 12416524425)) (lf 1695887) (lf 3178785)) (node (node (lf 9887652997285959254020) (lf 1112503466297262088) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 1466515) (lf 8523620383) (lf 3539303)) (node (node (lf 10671546503) (lf 846775148047990832) (lf 10671546503) (lf 10671546503)) (lf 106115557187741) (lf 139104127590573) (lf 1026927927893983260)) (node (node (lf 105014166282383) (lf 7231970428395444469768) (lf 105014166282383) (lf 105014166282383)) (lf 98530627489893313900199942) (lf 1711436586065690684) (lf 1026927930309902400))) (node (node (node (lf 13221568645) (lf 138548129792096) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 7674692296060883664922) (lf 12684992653) (lf 12684992653)) (lf 14430134419) (lf 3473717)) (node (node (lf 783713206245908614) (lf 1112496869495832588) (lf 783713206245908614) (lf 783713206245908614)) (lf 1564823) (lf 1603345245797105732) (lf 3424633)) (node (node (lf 828750302635278472) (lf 1112503469786923068) (lf 828750302635278472) (lf 828750302635278472)) (lf 4228341791) (lf 1007733) (lf 878307491728326696)) (node (node (lf 10625756950164884652056) (lf 6493947545257412608012) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 14027399367) (lf 16980484285) (lf 117660831187030))) (node (node (node (lf 13355786375) (lf 774706004842872862) (lf 13355786375) (lf 13355786375)) (node (lf 12819226767) (lf 8707709967489032486944) (lf 12819226767) (lf 12819226767)) (lf 14430150857) (lf 3178821)) (node (node (lf 114908697043081) (lf 891811142040076302) (lf 114908697043081) (lf 114908697043081)) (lf 12416622745) (lf 1612353544697692198) (lf 107212853870620)) (node (node (lf 1286173) (lf 6493884492663606050824) (lf 1286173) (lf 1286173)) (lf 35738356162593) (lf 16980549861) (lf 107213927415852)) (node (node (lf 11611218053) (lf 7305757406889440149516) (lf 11611218053) (lf 11611218053)) (lf 876623) (lf 3252619) (lf 139651063988336))) (node (node (node (lf 92919001391241) (lf 630578722608611336) (lf 92919001391241) (lf 92919001391241)) (node (lf 11216124835161333661736) (lf 8707800048277673082928) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 16980336853) (lf 3260753)) (node (node (lf 14161240211) (lf 1112503467505221658) (lf 14161240211) (lf 14161240211)) (lf 35738222026781) (lf 126459139653800) (lf 138551552508028)) (node (node (lf 10805813389) (lf 6936669400828223897608) (lf 10805813389) (lf 10805813389)) (lf 581699) (lf 206716307161144) (lf 107214464221236)) (node (node (lf 1384489) (lf 7231844330904412749838) (lf 1384489) (lf 1384489)) (lf 13758931085) (lf 3211535) (lf 900805697045331996)))) (node (node (node (node (lf 1597575) (lf 864793392700719162) (lf 1597575) (lf 1597575)) (node (lf 1523884) (lf 6936696432321592819738) (lf 1523884) (lf 1523884)) (lf 1513262256791076936) (lf 3457315)) (node (node (lf 918828892453732493) (lf 806229005090111500) (lf 918828892453732493) (lf 918828892453732493)) (lf 16443220149) (lf 12913288357932064948254) (lf 3309933)) (node (node (lf 1253401) (lf 1112496871911751728) (lf 1253401) (lf 1253401)) (lf 106115557138605) (lf 138554371571884) (lf 900827138461597726)) (node (node (lf 855771900802187414) (lf 7674728314962298044424) (lf 855771900802187414) (lf 855771900802187414)) (lf 8486466157489772093634) (lf 16980598973) (lf 963880284506996808))) (node (node (node (lf 1105927) (lf 7895918118056491204636) (lf 1105927) (lf 1105927)) (node (lf 12684992653) (lf 8707745992987516633114) (lf 12684992653) (lf 12684992653)) (lf 5704933445) (lf 3473719)) (node (node (lf 927837191354310790) (lf 936847138179645452) (lf 927837191354310790) (lf 927837191354310790)) (lf 1515577) (lf 1876195) (lf 3539321)) (node (node (lf 85232590831888008332066826) (lf 1112503470323793988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 12953575611) (lf 2056439) (lf 107213658980392)) (node (node (lf 88521357598865) (lf 8707556834106585333772) (lf 88521357598865) (lf 88521357598865)) (lf 13490512009) (lf 17114816703) (lf 13087211616))) (node (node (node (lf 13355901063) (lf 7379562412976084877352) (lf 13355901063) (lf 13355901063)) (node (lf 12819226767) (lf 7674737335355692335136) (lf 12819226767) (lf 12819226767)) (lf 117661972889752) (lf 3162439)) (node (node (lf 114909770817673) (lf 1062947927880466446) (lf 114909770817673) (lf 114909770817673)) (lf 864792845361676440) (lf 1892519) (lf 107214061830190)) (node (node (lf 1946378253) (lf 7674476113383164837896) (lf 1946378253) (lf 1946378253)) (lf 11806208975238511067168) (lf 16443547829) (lf 878307492130979886)) (node (node (lf 15369347205) (lf 7674728317161321299980) (lf 15369347205) (lf 15369347205)) (lf 1695949) (lf 3383707) (lf 711652313672171544))) (node (node (node (lf 7379382255801213173892) (lf 806229004821676040) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 106114751766697) (lf 7674737350748855124028) (lf 106114751766697) (lf 106114751766697)) (lf 16980222109) (lf 3162463)) (node (node (lf 5704491033) (lf 1112496870838009888) (lf 5704491033) (lf 5704491033)) (lf 68723570860085) (lf 8255283307) (lf 900827138058944536)) (node (node (lf 1302559) (lf 8707556831907562078216) (lf 1302559) (lf 1302559)) (lf 1859779) (lf 8389615675) (lf 900827140340645946)) (node (node (lf 10920724719606218145800) (lf 6936768483318561112078) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1695823) (lf 3326223) (lf 756691608480841758)))) (node (node (node (node (lf 872488965) (lf 105562780926016) (lf 872488965) (lf 872488965)) (node (lf 59927477755949) (lf 8707583863400931000346) (lf 59927477755949) (lf 59927477755949)) (lf 941365585509941392) (lf 3457321)) (node (node (lf 9961593105863866925062) (lf 1112477078286237708) (lf 9961593105863866925062) (lf 9961593105863866925062)) (lf 93696104730989123072213014) (lf 6913040483) (lf 3457393)) (node (node (lf 10330428900450345598984) (lf 1112503468981616688) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 139101174472877) (lf 17047535790) (lf 1026927928028200990)) (node (node (lf 1318945) (lf 8707800026287440527368) (lf 1318945) (lf 1318945)) (lf 8486466157489704943750) (lf 2072821) (lf 109964249923656))) (node (node (node (lf 4764803079) (lf 774704905331245084) (lf 4764803079) (lf 4764803079)) (node (lf 26941189316623) (lf 6936768493214165762080) (lf 26941189316623) (lf 26941189316623)) (lf 1745093) (lf 3195197)) (node (node (lf 114908697059469) (lf 1112518859728715788) (lf 114908697059469) (lf 114908697059469)) (lf 8120639541) (lf 1941733) (lf 3416479)) (node (node (lf 102815008792731) (lf 1112503470458011718) (lf 102815008792731) (lf 102815008792731)) (lf 12819325103) (lf 8389599349) (lf 878304193461829676)) (node (node (lf 106113677861009) (lf 7674566187574735667212) (lf 106113677861009) (lf 106113677861009)) (lf 13490495625) (lf 17047716032) (lf 125357412712548))) (node (node (node (lf 40134926082057) (lf 864785692898099244) (lf 40134926082057) (lf 40134926082057)) (node (lf 35737416622121) (lf 7305757426680649449520) (lf 35737416622121) (lf 35737416622121)) (lf 1794139) (lf 3162443)) (node (node (lf 7674638256168252850316) (lf 806241100657721370) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12685107355) (lf 15503777959) (lf 109964250185800)) (node (node (lf 4093911069) (lf 6493893499862860808200) (lf 4093911069) (lf 4093911069)) (lf 106115557171361) (lf 1040503) (lf 107214061568046)) (node (node (lf 125356406571140) (lf 8707800028486463782924) (lf 125356406571140) (lf 125356406571140)) (lf 1794255) (lf 3326217) (lf 1026904287588679704))) (node (node (node (lf 7379454317793767399556) (lf 806241099449761800) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 797232803100295312) (lf 8707755023276515573828) (lf 797232803100295312) (lf 797232803100295312)) (lf 138553096503452) (lf 3473761)) (node (node (lf 10182981059645553131524) (lf 936847139521822752) (lf 10182981059645553131524) (lf 10182981059645553131524)) (lf 35738221977629) (lf 68726792478821) (lf 107212585238552)) (node (node (lf 4228128799) (lf 7305631303900850290696) (lf 4228128799) (lf 4228128799)) (lf 11953940559313576148996) (lf 16980598971) (lf 1035935129162006586)) (node (node (lf 11342766217) (lf 8707655914397899292686) (lf 11342766217) (lf 11342766217)) (lf 647239) (lf 3490073) (lf 900806796556959774))))) (node (node (node (node (node (lf 155655) (lf 864785696119324716) (lf 155655) (lf 155655)) (node (lf 1384585) (lf 7305793436785970806798) (lf 1384585) (lf 1384585)) (lf 14027448463) (lf 3293467)) (node (node (lf 1206980094170578948) (lf 891811141637423112) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 417811) (lf 6510272591) (lf 3359079)) (node (node (lf 14429659287) (lf 1062937480976498720) (lf 14429659287) (lf 14429659287)) (lf 95509714816837451367415836) (lf 13429734148749317144620) (lf 900827138327379996)) (node (node (lf 88521357615247) (lf 7305703361494888349704) (lf 88521357615247) (lf 88521357615247)) (lf 8412670172895966150788) (lf 68727732019261) (lf 900827140743299136))) (node (node (node (lf 565253) (lf 117657408766038) (lf 565253) (lf 565253)) (node (lf 1548461) (lf 8707655920994969059354) (lf 1548461) (lf 1548461)) (lf 5839167571) (lf 3326257)) (node (node (lf 96217938927759) (lf 882782497342382092) (lf 96217938927759) (lf 96217938927759)) (lf 1564851) (lf 64328745918533) (lf 3252619)) (node (node (lf 10805780617) (lf 936852081955274803) (lf 10805780617) (lf 10805780617)) (lf 4362592303) (lf 202317723697232) (lf 878297596123529256)) (node (node (lf 53330676293661) (lf 7674485122781442850828) (lf 53330676293661) (lf 53330676293661)) (lf 44535120437257) (lf 16980549869) (lf 116561319690324))) (node (node (node (lf 9597689991) (lf 9298023790048298139676) (lf 9597689991) (lf 9597689991)) (node (lf 11879702695) (lf 7231970441589584003104) (lf 11879702695) (lf 11879702695)) (lf 14430134423) (lf 3440961)) (node (node (lf 114909770817679) (lf 846775145766289422) (lf 114909770817679) (lf 114909770817679)) (lf 8120639513) (lf 16443613413) (lf 3441023)) (node (node (lf 981886983952629915) (lf 5239505895649074839560) (lf 981886983952629915) (lf 981886983952629915)) (lf 17114325151) (lf 8389566517) (lf 1026927928967725100)) (node (node (lf 864779649611399312) (lf 7674638245168773726220) (lf 864779649611399312) (lf 864779649611399312)) (lf 1646729) (lf 3162371) (lf 1135033563021803622))) (node (node (node (lf 9740205152083657170948) (lf 864793389479493690) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 62126769446957) (lf 8707746005082144538672) (lf 62126769446957) (lf 62126769446957)) (lf 2056411) (lf 3178833)) (node (node (lf 1812127763) (lf 891811142845382682) (lf 1812127763) (lf 1812127763)) (lf 1548349) (lf 15436906696) (lf 9664593931)) (node (node (lf 10805813403) (lf 8707502788712033533960) (lf 10805813403) (lf 10805813403)) (lf 12953460897) (lf 2023639) (lf 107214464090164)) (node (node (lf 11745435815) (lf 7674539167076483022862) (lf 11745435815) (lf 11745435815)) (lf 14027432077) (lf 3293453) (lf 774704907478728732)))) (node (node (node (node (lf 1204357) (lf 95667176210478) (lf 1204357) (lf 1204357)) (node (lf 12550791341) (lf 8707754993589701623822) (lf 12550791341) (lf 12550791341)) (lf 1712209) (lf 3211553)) (node (node (lf 95118293082253) (lf 1062947927477813256) (lf 95118293082253) (lf 95118293082253)) (lf 1482805) (lf 8523538463) (lf 3178861)) (node (node (lf 14429708439) (lf 846773494955343920) (lf 14429708439) (lf 14429708439)) (lf 103916399665325) (lf 138554371768524) (lf 107212853608476)) (node (node (lf 87421577519247) (lf 7305757404690416893960) (lf 87421577519247) (lf 87421577519247)) (lf 98531217785703672605851654) (lf 1711436585663037500) (lf 107215269527616))) (node (node (node (lf 1155205) (lf 9664659568) (lf 1155205) (lf 1155205)) (node (lf 15906349229) (lf 8707709964190497603610) (lf 15906349229) (lf 15906349229)) (lf 14698569875) (lf 3522869)) (node (node (lf 927828394321764486) (lf 891811141905858572) (lf 927828394321764486) (lf 927828394321764486)) (lf 2023615) (lf 1603345246266892356) (lf 3449251)) (node (node (lf 1269787) (lf 891820490371940420) (lf 1269787) (lf 1269787)) (lf 8523341883) (lf 1007715) (lf 900827139132686376)) (node (node (lf 10625756967207516225564) (lf 7231817308207136849932) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 14027399367) (lf 2089087) (lf 1144031966183538774))) (node (node (node (lf 10134610055) (lf 9371720695450234617886) (lf 10134610055) (lf 10134610055)) (node (lf 1564847) (lf 7305793446681575456800) (lf 1564847) (lf 1564847)) (lf 14430150809) (lf 3195205)) (node (node (lf 97317584773261) (lf 1112497969141694478) (lf 97317584773261) (lf 97317584773261)) (lf 12953526441) (lf 1892579) (lf 107212988088350)) (node (node (lf 2214830107) (lf 6936606350433440595976) (lf 2214830107) (lf 2214830107)) (lf 35738221944865) (lf 16980549845) (lf 1135014320024813612)) (node (node (lf 15369347241) (lf 7674692288364302270476) (lf 15369347241) (lf 15369347241)) (lf 647179) (lf 3326211) (lf 138551552344184))) (node (node (node (lf 110511187435657) (lf 1112466082901360648) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524526737) (lf 7305793462074738245692) (lf 97318524526737) (lf 97318524526737)) (lf 14698586269) (lf 3293521)) (node (node (lf 945853788618670227) (lf 792721498770374688) (lf 945853788618670227) (lf 945853788618670227)) (lf 68723839311931) (lf 15436677288) (lf 139651064135806)) (node (node (lf 12684894365) (lf 7231817306008113594376) (lf 12684894365) (lf 12684894365)) (lf 1614019) (lf 2056315) (lf 107214464286772)) (node (node (lf 26940786663433) (lf 7305631307199385174030) (lf 26940786663433) (lf 26940786663433)) (lf 1941709) (lf 3244303) (lf 85771571429404)))) (node (node (node (node (lf 1597587) (lf 102264245846074) (lf 1597587) (lf 1597587)) (node (lf 1523886) (lf 7231844337501482516506) (lf 1523886) (lf 1523886)) (lf 1513271052884099144) (lf 3522851)) (node (node (lf 918828892453707908) (lf 720652909616037900) (lf 918828892453707908) (lf 918828892453707908)) (lf 1098981675520925874) (lf 12913288354633530064926) (lf 3342701)) (node (node (lf 1677910025) (lf 891811144321777712) (lf 1677910025) (lf 1677910025)) (lf 106115557138589) (lf 1135037413527748780) (lf 954870333990141982)) (node (node (lf 855771900802187406) (lf 8707745983091911983112) (lf 855771900802187406) (lf 855771900802187406)) (lf 7896134315035445444742) (lf 16980599021) (lf 109964249792584))) (node (node (node (lf 1006706695) (lf 711654509474201628) (lf 1006706695) (lf 1006706695)) (node (lf 15906218125) (lf 7674737332057157451802) (lf 15906218125) (lf 15906218125)) (lf 7852433477) (lf 3522871)) (node (node (lf 79724190736521) (lf 936825696293617676) (lf 79724190736521) (lf 79724190736521)) (lf 4362543157) (lf 15906676963) (lf 3187075)) (node (node (lf 85232590957989897477251082) (lf 1062957276212330564) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 12953575599) (lf 2056403) (lf 1135014319756378152)) (node (node (lf 106113677910161) (lf 6493974566855176880140) (lf 106113677910161) (lf 106113677910161)) (lf 14027399365) (lf 2089151) (lf 138551552344160))) (node (node (node (lf 13356032135) (lf 810742497369554988) (lf 13356032135) (lf 13356032135)) (node (lf 1450033) (lf 8707755003485306273824) (lf 1450033) (lf 1450033)) (lf 14363033752) (lf 3211591)) (node (node (lf 6493974569610265067656) (lf 1112518859862933518) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1531963) (lf 15503777959) (lf 107214464483380)) (node (node (lf 4093878299) (lf 8707493781512778776584) (lf 4093878299) (lf 4093878299)) (lf 12953575613) (lf 16443416757) (lf 900827139535339566)) (node (node (lf 98967590600836) (lf 8707745985290935238668) (lf 98967590600836) (lf 98967590600836)) (lf 1679555) (lf 3178761) (lf 774702708455473176))) (node (node (node (lf 7379454313395251101828) (lf 1112473779482869768) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 106114751766673) (lf 8707755018878469062716) (lf 106114751766673) (lf 106114751766673)) (lf 138553096569036) (lf 3211615)) (node (node (lf 5704687641) (lf 891811143248035872) (lf 5704687641) (lf 5704687641)) (lf 68723570860077) (lf 1941613) (lf 107212585041944)) (node (node (lf 18144022454287) (lf 6493974564656153624584) (lf 18144022454287) (lf 18144022454287)) (lf 1613893) (lf 8523833451) (lf 954870335869190202)) (node (node (lf 11342766217) (lf 7231916388498450808846) (lf 11342766217) (lf 11342766217)) (lf 5436465223) (lf 3195157) (lf 774706006990356510)))) (node (node (node (node (lf 73733) (lf 1135012668878323776) (lf 73733) (lf 73733)) (node (lf 59926672416781) (lf 6936768489915630878746) (lf 59926672416781) (lf 59926672416781)) (lf 941365585509941392) (lf 3522857)) (node (node (lf 9961593105864873598986) (lf 792710503654096908) (lf 9961593105864873598986) (lf 9961593105864873598986)) (lf 1515699) (lf 6913024035) (lf 3482023)) (node (node (lf 88520954929289) (lf 1062946276330856496) (lf 88520954929289) (lf 88520954929289)) (lf 139101174472861) (lf 15436726446) (lf 107212987826206)) (node (node (lf 53328528793629) (lf 5903597691702104670220) (lf 53328528793629) (lf 53328528793629)) (lf 1646665) (lf 16980549821) (lf 109964249989192))) (node (node (node (lf 1543626759) (lf 9297942725255005323292) (lf 1543626759) (lf 1543626759)) (node (lf 34637904994319) (lf 7231916398394055458848) (lf 34637904994319) (lf 34637904994319)) (lf 2007253) (lf 3277117)) (node (node (lf 88520417992841) (lf 806232303759261710) (lf 88520417992841) (lf 88520417992841)) (lf 4362543145) (lf 16443547845) (lf 3441021)) (node (node (lf 102815008776339) (lf 1062958375723958342) (lf 102815008776339) (lf 102815008776339)) (lf 12819325087) (lf 8121131109) (lf 900827139401121836)) (node (node (lf 725166411895472272) (lf 8707583855704349605900) (lf 725166411895472272) (lf 725166411895472272)) (lf 13490495625) (lf 17047716032) (lf 125357412778084))) (node (node (node (lf 9740061028098481635332) (lf 9371909854331165917228) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62125695688745) (lf 7674692308155511570480) (lf 62125695688745) (lf 62125695688745)) (lf 745555) (lf 3195211)) (node (node (lf 7674638256168252850312) (lf 846775146571595802) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 16845873339) (lf 15504023753) (lf 117660831580246)) (node (node (lf 33537319477261) (lf 6936615357632695353352) (lf 33537319477261) (lf 33537319477261)) (lf 12953559225) (lf 974951) (lf 878304193998700596)) (node (node (lf 3154452519) (lf 5903651735997144842254) (lf 3154452519) (lf 3154452519)) (lf 1794243) (lf 3178765) (lf 83572548304920))) (node (node (node (lf 106507) (lf 792708309194244104) (lf 106507) (lf 106507)) (node (lf 864788446778294416) (lf 8707800059272789360708) (lf 864788446778294416) (lf 864788446778294416)) (lf 1135026967093543068) (lf 3490145)) (node (node (lf 2080579607) (lf 936836691409895456) (lf 2080579607) (lf 2080579607)) (lf 68723570810925) (lf 68727060930661) (lf 1135014318682636312)) (node (node (lf 2080595983) (lf 7674566185375712411656) (lf 2080595983) (lf 2080595983)) (lf 11953940565910645915652) (lf 17114816731) (lf 107214866874426)) (node (node (lf 11879653513) (lf 7231970431693979353102) (lf 11879653513) (lf 11879653513)) (lf 5302181903) (lf 3162395) (lf 86871083057182))))) (node (node (node (node (node (lf 548883) (lf 900814493138354220) (lf 548883) (lf 548883)) (node (lf 101716705222793) (lf 7674728318260832927758) (lf 101716705222793) (lf 101716705222793)) (lf 1695943) (lf 3326235)) (node (node (lf 1206988890263601156) (lf 1112497968739041288) (lf 1206988890263601156) (lf 1206988890263601156)) (lf 1482931) (lf 8523620439) (lf 3408231)) (node (node (lf 10671546515) (lf 1112518861070893088) (lf 10671546515) (lf 10671546515)) (lf 106115557187765) (lf 13429788193594314407980) (lf 954870333855924252)) (node (node (lf 105014166282395) (lf 7674638242969750470664) (lf 105014166282395) (lf 105014166282395)) (lf 1630279) (lf 14020088513050675347516) (lf 954870336271843392))) (node (node (node (lf 9463472261) (lf 9664594016) (lf 9463472261) (lf 9463472261)) (node (lf 1417357) (lf 7231970438291049119770) (lf 1417357) (lf 1417357)) (lf 6107603027) (lf 3375413)) (node (node (lf 113811198713999) (lf 882803942651101196) (lf 113811198713999) (lf 113811198713999)) (lf 1466535) (lf 13134604257418382426180) (lf 3375481)) (node (node (lf 12416458905) (lf 936852088599216188) (lf 12416458905) (lf 12416458905)) (lf 4362592287) (lf 202317723697200) (lf 878300894658461736)) (node (node (lf 53330676293657) (lf 8707502790911056789516) (lf 53330676293657) (lf 53330676293657)) (lf 13490512069) (lf 139104664527037) (lf 116561319755860))) (node (node (node (lf 10134560903) (lf 7379472335485979164702) (lf 10134560903) (lf 10134560903)) (node (lf 11745419407) (lf 7305757417884556427296) (lf 11745419407) (lf 11745419407)) (lf 14430036119) (lf 3522881)) (node (node (lf 88520417976457) (lf 882803942785318926) (lf 88520417976457) (lf 88520417976457)) (lf 12953526453) (lf 15906676933) (lf 3473791)) (node (node (lf 981886983818403986) (lf 5682227753418909384712) (lf 981886983818403986) (lf 981886983818403986)) (lf 1581121) (lf 7852564565) (lf 1035935128222482476)) (node (node (lf 1306097771362959395) (lf 8707655913298387664908) (lf 1306097771362959395) (lf 1306097771362959395)) (lf 647235) (lf 3195139) (lf 13087211632))) (node (node (node (lf 84122371432583) (lf 630578718045208584) (lf 84122371432583) (lf 84122371432583)) (node (lf 62126769446953) (lf 7674737344151785357360) (lf 62126769446953) (lf 62126769446953)) (lf 1794203) (lf 3211601)) (node (node (lf 5570256915) (lf 1112497969947000858) (lf 5570256915) (lf 5570256915)) (lf 35738222026805) (lf 15436906664) (lf 13087408240)) (node (node (lf 10537361549) (lf 5903651732698609958920) (lf 10537361549) (lf 10537361549)) (lf 7121298999747529801888) (lf 206716307161204) (lf 1026927929504596020)) (node (node (lf 15503532199) (lf 8707556835206096961550) (lf 15503532199) (lf 15503532199)) (lf 1679557) (lf 3326221) (lf 783712106733486108)))) (node (node (node (node (lf 1597573) (lf 864790094165835828) (lf 1597573) (lf 1597573)) (node (lf 12483674284) (lf 8707800029585975410702) (lf 12483674284) (lf 12483674284)) (lf 62128917192777) (lf 3277089)) (node (node (lf 918820095555379332) (lf 1112518859460280328) (lf 918820095555379332) (lf 918820095555379332)) (lf 11363716799950966136882) (lf 12913153246644708950046) (lf 3195245)) (node (node (lf 14429642887) (lf 1112492473865175088) (lf 14429642887) (lf 14429642887)) (lf 139100906021045) (lf 138554371768492) (lf 107212853674012)) (node (node (lf 105014032031887) (lf 7674692286165279014920) (lf 105014032031887) (lf 105014032031887)) (lf 98531217821735768159698950) (lf 16980599021) (lf 107215269593152))) (node (node (node (lf 13221601413) (lf 138548129792112) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 7305793443383040573466) (lf 15906218125) (lf 15906218125)) (lf 8043744303020015894674) (lf 3359031)) (node (node (lf 927837190414786694) (lf 1112497969007476748) (lf 927837190414786694) (lf 927837190414786694)) (lf 2023575) (lf 15906676963) (lf 3473785)) (node (node (lf 32437673631771) (lf 1112497972765573188) (lf 32437673631771) (lf 32437673631771)) (lf 4228243487) (lf 111830139851395718072385586) (lf 107213658783784)) (node (node (lf 10625756967207516209176) (lf 7305604284502109274124) (lf 10625756967207516209176) (lf 10625756967207516209176)) (lf 1646791) (lf 1720444884832141374) (lf 125357412614240))) (node (node (node (lf 11208351879) (lf 900806794409476126) (lf 11208351879) (lf 11208351879)) (node (lf 1433743) (lf 7674728328156437577760) (lf 1433743) (lf 1433743)) (lf 14295834777) (lf 3227973)) (node (node (lf 114909770817677) (lf 936847138313863182) (lf 114909770817677) (lf 114909770817677)) (lf 12953526425) (lf 15504007367) (lf 107213659177000)) (node (node (lf 18143888236557) (lf 7231754255613330292744) (lf 18143888236557) (lf 18143888236557)) (lf 35737953509409) (lf 16980549813) (lf 1144021519279570988)) (node (node (lf 15369412777) (lf 8707709956493916209164) (lf 15369412777) (lf 15369412777)) (lf 876635) (lf 3514795) (lf 139651063988344))) (node (node (node (lf 110512261177481) (lf 806222407751811080) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524493969) (lf 7674728343549600366652) (lf 97318524493969) (lf 97318524493969)) (lf 16980336797) (lf 3342673)) (node (node (lf 5704458259) (lf 806241101060374560) (lf 5704458259) (lf 5704458259)) (lf 33539064504365) (lf 15302459560) (lf 878296495538143256)) (node (node (lf 12684861581) (lf 7305604282303086018568) (lf 12684861581) (lf 12684861581)) (lf 1630403) (lf 8523849851) (lf 1135014320561684532)) (node (node (lf 31339370061833) (lf 7674566188674247294990) (lf 31339370061833) (lf 31339370061833)) (lf 1679501) (lf 3260687) (lf 85771571560476)))) (node (node (node (node (lf 106662426886276) (lf 102264245977146) (lf 106662426886276) (lf 106662426886276)) (node (lf 1417261) (lf 7305631313796454940698) (lf 1417261) (lf 1417261)) (lf 1513271053890756686) (lf 3375401)) (node (node (lf 1171471) (lf 806232303625043980) (lf 1171471) (lf 1171471)) (lf 466983) (lf 6510223393) (lf 3285391)) (node (node (lf 2214797321) (lf 1112497971423395888) (lf 2214797321) (lf 2214797321)) (lf 139101174472885) (lf 17114652847) (lf 963877533244899358)) (node (node (lf 855771900802154638) (lf 7674737322161552801800) (lf 855771900802154638) (lf 855771900802154638)) (lf 8486430125394151096454) (lf 139105067180221) (lf 1026930679290298440))) (node (node (node (lf 1543577607) (lf 711654510547943452) (lf 1543577607) (lf 1543577607)) (node (lf 130304812884109) (lf 8707755000186771390490) (lf 130304812884109) (lf 130304812884109)) (lf 1745107) (lf 3359035)) (node (node (lf 88520417992845) (lf 1112503466565697548) (lf 88520417992845) (lf 88520417992845)) (lf 3825639465) (lf 16443613413) (lf 3219847)) (node (node (lf 85232590957988797898440714) (lf 1112518863486812228) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 12953575583) (lf 9224480056518695862450) (lf 1144021519011135528)) (node (node (lf 88521223381137) (lf 7231844329804901122060) (lf 88521223381137) (lf 88521223381137)) (lf 14027399365) (lf 17114833089) (lf 139651063988320))) (node (node (node (lf 7305658333200028598407) (lf 837764095133827116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189365801) (lf 8707800039481580060704) (lf 26941189365801) (lf 26941189365801)) (lf 14362935448) (lf 3227975)) (node (node (lf 7674566190327676371080) (lf 806232304564568090) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 94905178124558541550665754) (lf 15504007367) (lf 107214867136570)) (node (node (lf 33537051025421) (lf 5682236760618164142088) (lf 33537051025421) (lf 33537051025421)) (lf 106115691323553) (lf 1135041811574325428) (lf 963877534318641198)) (node (node (lf 125355869667460) (lf 7674737324360576057356) (lf 125355869667460) (lf 125355869667460)) (lf 1794253) (lf 3211529) (lf 864774701003046936))) (node (node (node (lf 7379454317793297612932) (lf 1112477078017802248) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 106114751733905) (lf 8707800054874742849596) (lf 106114751733905) (lf 106114751733905)) (lf 119860996178076) (lf 3318163)) (node (node (lf 10182836931263069306884) (lf 1112497970349654048) (lf 10182836931263069306884) (lf 10182836931263069306884)) (lf 68723570860061) (lf 62129722712165) (lf 1026927927625547800)) (node (node (lf 2214846491) (lf 6936696422425988169736) (lf 2214846491) (lf 2214846491)) (lf 55531042054213) (lf 8255266875) (lf 107214866743354)) (node (node (lf 1384615) (lf 7305703364793423233038) (lf 1384615) (lf 1384615)) (lf 663631) (lf 3227925) (lf 810734804009386014)))) (node (node (node (node (lf 4630585349) (lf 109960827240520) (lf 4630585349) (lf 4630585349)) (node (lf 59927477723149) (lf 7231916395095520575514) (lf 59927477723149) (lf 59927477723149)) (lf 114912791199888) (lf 3522863)) (node (node (lf 81605370723245044522893318) (lf 806241099718197260) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (lf 1564857) (lf 126459139875010) (lf 3359091)) (node (node (lf 10805780631) (lf 1062947930162167856) (lf 10805780631) (lf 10805780631)) (lf 139100905971869) (lf 17047339182) (lf 107212987891742)) (node (node (lf 53328528793625) (lf 6493893502061884063756) (lf 53328528793625) (lf 53328528793625)) (lf 44535120453701) (lf 2072813) (lf 1135017070347386952))) (node (node (node (lf 2617368583) (lf 810733701276532764) (lf 2617368583) (lf 2617368583)) (node (lf 1360121175547961382) (lf 7305703374689027883040) (lf 1360121175547961382) (lf 1360121175547961382)) (lf 1761367) (lf 3309885)) (node (node (lf 97316511015049) (lf 1112477078420455438) (lf 97316511015049) (lf 97316511015049)) (lf 8120705081) (lf 2007269) (lf 3539325)) (node (node (lf 120409073901723) (lf 1112518863621029958) (lf 120409073901723) (lf 120409073901723)) (lf 17114325179) (lf 8121131093) (lf 954870334929666092)) (node (node (lf 864779649745649816) (lf 6936768482219049484300) (lf 864779649745649816) (lf 864779649745649816)) (lf 1712329) (lf 17047716032) (lf 1135032463510175844))) (node (node (node (lf 9740205143286557491204) (lf 94565516967980) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 62126769446959) (lf 8707709976285125509168) (lf 62126769446959) (lf 62126769446959)) (lf 1007707) (lf 3244363)) (node (node (lf 7674638256168252833928) (lf 1112492472388780058) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12819325083) (lf 15504023721) (lf 13087408224)) (node (node (lf 4093878285) (lf 7231763262812585050120) (lf 4093878285) (lf 4093878285)) (lf 12953559217) (lf 974935) (lf 878307492533633076)) (node (node (lf 6912548903) (lf 6493947546356924235790) (lf 6912548903) (lf 6912548903)) (lf 119860593524930) (lf 3195149) (lf 1134990678645768216))) (node (node (node (lf 122891) (lf 846775145363636232) (lf 122891) (lf 122891)) (node (lf 434227) (lf 8707800060372300988486) (lf 434227) (lf 434227)) (lf 138552693850268) (lf 3514795)) (node (node (lf 5838675991) (lf 1112503467907874848) (lf 5838675991) (lf 5838675991)) (lf 68723570810909) (lf 62129722662957) (lf 878300893853155356)) (node (node (lf 2080563215) (lf 8707583853505326350344) (lf 2080563215) (lf 2080563215)) (lf 8412670172896167502018) (lf 17114816699) (lf 107214866939962)) (node (node (lf 1450153) (lf 7305757407988951777294) (lf 1450153) (lf 1450153)) (lf 647183) (lf 3195163) (lf 1026907586123563038))))))
set_option maxRecDepth 524288 in
private def p21971 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfcc1e683f713ae294c044834d0bca177c33b86b70c4618341348239016600a40b981a9035a0f140d3463d8d1a18f41ff89fe8c7b0fdc31e8697042e086c58b8a7f019e2a9a34bc63d0d2e2c2406783e502d600b40474b098d1a0fdc1ff8a0a8d2f0fdc34b8b2116120f0e1e1842096131a345844b218c7a0fdc346869701a62c261ff8a0d13462c8c4b0469793ae057c584463d8c7a056c590468f805a2d0a33fc3730a6d18f6346863d04362ce231ec67f0d1a2c841a6868f04720ffc31e4691844e084231ec3cb141a141c34886970c7a2d34181468f869a0f2c13486210d6e1a3c2838b3987fe2832590c68d07fe27b233fcb4b162e0f2c33f834d16721adc310826904722c845ad85069643276458e85e50cee18fc5904b39879a0f2c34785df0a0e02244ec4b3582b6294a31dc6b70c752cbe167836696032c1c0e1468d87ee0fcc59c8b01016e1a3453983e5165e052c5b44b2f8d1a2ce45808a75012e0f2c59e8173030a28a45708b2f0c0e141c32086948d1b2ce458080b707ee0fcc346814b16d62cd40c2815514691a3659c8b01016e0fdc5a88b3f02e606145b283cd07960f2453f8a350d1a141a59fcb0116722cf61f98b3496032cf453a89cb043a00845804b3d96720fdc58b8b3d167e03141f98b62967f0fcc4eb8b3f02ae2c940c28a3496c308e41a38268967f29fc4eb8b23132d2cf658b8b39079a0f2c1e48b6102e6061459f850713b228dc0448b3d0bb92cfe1e68693167e19dc4d785e501112d8659c83f7162e2c2406283f3166d2ce61fb8b6116722d9c5394b3996c20fdc59c814b02b60fcc52980bb16d70f945b4c08f169f002c57d4b3996c20fdc5b48b4f02e62d9c1a68b51079629fc283868f0d222ce435b8697146a183431e81a906060b541f7816708ce051c006808f022e2d525a7cb69069a0fdc5b083f3169e02ec59b4b4f96a20f2c53f8b4f0a0d2da61fb8b6114a62d9e05d8b6587ca0fcc20f4b6187ee0fcc5b08a75139629cc10e8b23131a01140608afa96c32d2c5b04b6387c6107a5b0c3f7162e2c245afc3f316bb0f8c5654b09879a0f2c53f8b0913ad2d6e34886970c7a2c825acca5302a228d25abc227154d2d5605a80bb132d2d4e0168b3296a3085c10d8a7f01762a9a5a7c68f0d221adc34b86210c7a09a41818239169b0b54113820e9697057c0ad89b8962f086c10c89d88cff0f3458b867f13712d2632085e6968f10ec23b4b1d879a2c725a2c24f04292b861e683c915c12d0e1138094968316c428f460f8d2e183a59cc3cd07922ce259fc3cd07921a363468b3d8d6a17f409a8b3b849e2c7a59cc68d0d6a17f45704b37849e02c259ac0b71636002c0564b33844e0752598c0b10166011406f4b2f965a283410d89fe965b085c595c24f04212ca602280b501592c9e1b683eb005e2b5a592c045017a02b2591c01b16012c861818b1f85aa085258ec15d01112c6e1f780b7163305ac0474b1787962954523821b0a0d2c5600d808696272be43364b0187962c02588c28d03b12c3e00d8060961b0b6c0a24603829e2bd40718ad48b3b1a5c30145938b26167429b4b0b844a075a580cb01010d2c26283867f8cfe0222583c35906c60ac2582c3d516070a2c00b4b018cfe141a57fcaf306a52bf612780b2834f044c0d3807703d609aa57dc24f015d2be633b862295ef0fb41ef4af580fa00840ac808495e706240c582b09507077c5414af18cee1a4a165c28705960a52577c05f0bd21ad42ea46638cc60f42576cadb0ccd2bae0118ae9810e2b9e2098ac18bce190433746c1810e178403085d98d4a176216bcac10d810a0635b868e825f0a0409782d695cb190c361c6c30d812b8e230817d02652b86071813295bf2b440434add8bd62b6e35b864c95b301dc06c4ad788760e0256ac13315a72a342ee4ad18bce19043284acf8cae1a942f646bf8aba2a0a323c6470c921afa31bc6c30c6d2b36257853695970efc20c4ac9824a01ca563c125037d2b1621b8536832b156415d8194953310a4224434386861472316c1f105362a6430b45d18ba218b2561c9b9136e0e7c4dd4317850e0c5c163854f05292b0636186a683e72afc0f9461b8d3a186a322c6450d571ab43554abf8c361a743574abd850e0b1c14a41958ad20a3c31486a8832306441558194957706ac2ef86b70c191a7e2e886468bf31ab42fc46898d3a1a222e9c5d30d3e14ba314c6bb0c5118be2e9862f05351a1636186848d371a7434d4ab98a3a134c1584ab7878a2ad609280768bf70e7c44245cf8b9e17ea559c2890ac215fc29b4ab18d0a1b0c30b4aaf92a6253c1cf8950955b119c0a14aab82d62aa6017808e954f00b42114aa5846a0fc401680908c9f1a94327439786de0e5a551c02f07d60242118c23101212a8605680af00ea01cc086834105a2079a2e5c0870bc2172c327837a953f100c20e408780fa021a54ec07f01352a6e12080ae8ca71ad43294a998d8618ba54bc04101352a56102807495271774548c6b50bd12a3e08e82b0951b1ad42fe4a8b8bfe1adc2f5467f8d2619dc2f2442387ca0242210c42107a6108a33ec67f0cf9079e2b181e705610cfe19f857f05c50d4e20580b2864f0c9c0d08352820b112408284589513126c2544a87856a09fc17c828e950b0ad417383509507126c2654a818396005a2b3c5590acd) (ReplayFast.packedGroup 6 0x22a03dc5df14e629744958927140201ec0a585e902a620ec5154b97876201ca2f4ca5d0bbe29cc50085e9172d2e7e56d85d68bd301ec0a5898f08ce006c01a807d1746021c2ee86b50bd202640b98145155a003407581ff173e08840eb4b9f9256249c25984bf173d2e8e10b83c69743119c5a34b97940229742ef8a73172e01ea41cc40707bd17de232883880f717f403d85f6973b00a400b483b81a20ec40928079037a081c0fc818703060ac22fbc07d131e00d400d80850bba178435a86a50bd217dc04c8173173a28ac3f78aad01d603840068467028a006c0ff8ba1107606fc08980f7051a08840ea483b84ea20ea5d0c92b124e085c0ea81d70aa612cc5cfc2e10a6d2d1e1f38b46973b01f44c78035003602142ee86b50bd205f404c407b81a20ec403d45fd8042059451580e300fa02142ee86b50bfa2b8a2efca5d012627342ef8b5b14012e6e1e983db08ed2e660898454972f054c5154b95896212f429b4b6987ce0db421d838496b70884349c241042119361dc88448bbf297453b80ff14ba0d94020807f06d62494494898f00361a4c5ad8a6f0742026c0ff86b70bbe19340438379042e09e411c8a970bd21ad42ea8b6381e6017a5adc69302960e1c49583e7077210ec23b845108c60412349c98f003601fc4928929010a177c35b869314de0e8404d4693931e006c52e836506da0f9c1dc843b06fe170c25085830d2503fe06883c500f5026e020807f06d6175c2f5865500be018404c809b071603fc19781dd0c592d662bd821296ab01fc2eb85eb00be0264089817303792d2e0238b4a812703341f7816b0446024a59bc0c7166d2d2e02482b0967f033458cc3ef163118b6587805f058218b2558cab103e12cde1f7816b166b009c0474b17873e008c58b84148bb719042ed4aab87ce2aaa58ec16515592c5e3338b8501092a661d184148d2701fc04285e50bba19dc35a86930bd2142454b8217041308e4108407b824a082403cc079001601ea422c36d07ce10ec0188380878f090c108430380762c3a0d3c303034e0fec53941a7834e0fd42918a7486070c0c1fb83f307f624e41e385b5830a0f2a1e3c3fb0b6a0f1a2fac2030561179e1ce84588b6b0fcc0b28aad00222bf21e4c04f04a202ba1e3c93916b106360c682b086070fec1e38a9902e60f241fb83f314a624e449d830307de2cd42da8a3502ce21143f8430387ee294c1a683c7165a275c58e815d0bca19dc31f8b3b06050f1e1fd8583153205cc1e481a707ee2cb41f98a5314fe13f41e383ef166a16d451a816716d116d61a683f316950f1e529834d02e609541f983c713ae2c740ae85e70bbe190435b86510c1a06a408985b90b8616d41b382a10326119c2fa8b9914f12a661f98b3707930fec1e4483988c614da1e4c3c9014a2c5c0d383f7165a0fcc529893912760d3454c83ef167e063c0b3884502b620e2422c4670b36164441ecb8316b520e612a8845107a0d9c12e82cd10712cfe54c8b5514a60d340b98b3e87932c5c1fd83c896b30fcc1e5433f867e2ce21e4c3f7165a0fcc5b183ef172e294c1a68b59146a05dc59d83c8962f2e541fd8b169733008c2e5837d073a2e0258bc1730b060fdc5968a9907de2d5458b8a53069a2cfe5ac8b3f14692a66529834d127605cc12a80df13ae2c740ae85df0d6e18340d48113078a115c22c810d15312e561fd8b94972f119c0b38aad028a00340088095041a02ca5cac58307ee2d8c1f78b55162e294c1a68b59146a05dc59f4b93878a01ca5c8c20b05612d7e5c8815d16bd2e464dd8157143118d614d86490c6917fe35b85fe971f089c5954b8d805a076256bc36d07ce0ef40158ad6971700a45c4c20503b12e1e2eb8b858d6e177a5c1c37107bd2e06218845896ff0db4018838296fb045c02f4b7b85120cfa5bcc01101592dde12582b096eb16d4129851e96db0cdc5b6819685570b3c155812a85c70a2419e82e28797093c1e54b7380222dc6127835296df0a241714b6d85420d9a350c34d04d1069e1fd81a68c73089c10946258c8218921e6c6a10a5d0f261e683c90c712dae07a81a896cf12845b2c4c909cd2d8e12a83f316c3093c5984b5f82a226c231cc303026a2a3431c4b5b890a14da1e5c3cb0a3d2d461ce84ee834f2d7c0d383f714e52d362df8b610a3d17d61f38b4c80cb1adc2fa406380ca00040314b4f8226070a210c3bf08410aae1558366969b0db41ef41a796be069a591c2d5060119e635285f68ce31aac33c463d8d5a19c2242c37307bd069e31e83f3034e0fdc53f821b07fe282c59183ef0b06121458b817314a60d341ff8a0b07e62d6451a8b4b849e2cf44cb8b3f822e2b840d488338bfa1ad4305448587de2c5c1f983ff1416294c49d8b59146a05dc12780b1016601341f7884b011a11ec41a8463090a11244194b3d808a02d40574b39849e147a591cb1b016e2d3a590c045004e02d403a4b1782ce2c26233847a93ff19bc308c6410c211a5e1a681ac834f069c31e83f707fe282c49c893b0b060fcc127851d09a6188c150804d15fd188e58385c28a0b06e42e143cb867e08520d3cb170c7a160c12a83f307960fdc53f89d714a62c741a683ff0bca282c33b86930c461414134826b094208e40f581a7015e02c400585c303b20cdc346c2c706cd069e4eb8a5302ba095406d80df008a)) (q (ReplayFast.packedGroup 6 0x2da2164c00517820b241f88027018e0f2e117809085930b242fe8a008777101c1e542c9939a0b241dd8bc1017a1ae454243bb978229cc5ed8a01017a0eec53789cd00460b240a5808b0bc2193c0928005124e24ac5ee807903f6082c5798b2507a62e041be84a117a92f761e28bc0977708a41028bba97b70b240a589cd077629bc011808b0bba2a441fe8041013205f40b28a2a8bbf0fa42ef43bb800a2f041f483bb0bbf12e42ef43bb87762f025eccb8501152f5e1f68bd58b3e14325e9c5eb170a02225e0c16b17812f462aa8294978300141148bc0979f0fa45e6c4b916fd2f064c789cd0592052c00d8bc101152f2e1f68510959b12dc5664bc987a61442344c68905352f1e056804d05610b260b582c8978b038c5e1c5eb0bfe19ca164c9cd059229bc0118217029602145e0c5dd04262a3416a814b02ca28ac261c0e304f90b2600282170062131c26181db03ae0b2414a45fd939a052c2fe4a8f82462a3a5dfc651169202125dec3790ca6192a5ddc0290976075a5dcc4bb0a212ede11c8092976b0cec5b74a83931e2a0c10344c387d2130c28a854d07092ece5c28084975f16041714bab820e042c00b4ba39522026221cc383070210e42a884b10a6d2dd60258016969f0d1c5a74005800a2734554c3ef02d61a3a53bc0e302651ab61f58aa88d3b04941e284588b6b10fc22843f3879a1a1a1abc17f0c6909160be869c840f263c08ec01b0109001600283f30d5a0ffc002ca77000a04740028ba3162a03fc4c74005800a249c2ee8a91040e280420585b4840f05cc04e80990472010453981f9880e134428e40d1806a0262002c20714ee0014068811d94ba087457140d1924e24ac5d18b15131e03440de81c1024604741ab8b4b056207e41228b3880f7101c1ca4005840e00145ba8a00800b01ec5d582070bba020c493892b000a28ac5568467028a03a4075802105c22ebc1028bb10a6e166c25f862309a6139a5d8c4b3099a127a5d7c09704aa17842ec85dd1522263c06c8035037a2a74089825d00b900165468a91000a05f404e8bad847208525d5ca5d078f08841e34ba9824a06f25d3c035173b05f404c46a5806a2a7203dc6a500f628045ce86b9830a1ae45154ba58812014457d4b9d80f628041038b7595422dcc5564aa1849e2a6e10a864196f61902323c3a1108a29ba26cc6470b1101ee3528ae300f605cc2ee8a91013202740208035047229cc4c7821509b22a8410a44d9880e2dec54d407b8d4a01ec2f582b3970a2b8a03dc6a500f6119c515817d013202740008239010e177410a8a8d000901ee3528ae316ea1a9403d82070bca2be41598269068e2b1a159c5dd151a08e410a800514560084159400585aa05f42308099000a04e2159c07b047229dc3528215047a08ec5ba8207155a0b8416f80e101d203ac15984d895e3049422b44d9924e24ac28e8ac709a62c1a159c5e515e2177403e8927124a24a449583d3080e11ec23b8a730b0615341b580410a12141c29b85c501321284278849f09b205fc0e382b105660a6a5bac6a500f6025c12a82070106249c495898f01b22c5400d8035037a07042f08a9d0132044c16785d9047205f402e8a2b03d6085455682df002203a41588b3989a607a2571c021010d2b56043800115392a8609e86ba953713442904a99840a01da54bc17d0ce62a1e0028098840f081c1f983ff0d5b0fec5008a7300a2134413cc3af072d081e0b28021029629dc13c808b0bba081c3568a00879713441cb4207924e102c1e541f983f2081c1584a8588120144056427d88c204da13cc217043a29741b281ff04f209f411c824101a22804042898f150700d42ee8a9115391aee025836f17391ae60b986b788c21a7235ac05108122bf2356ca8d02ca28ac071814b0ce51a9653b8217043a0f1c52e462d803618b2351c0451541180e04086028b97008c2e541058aca041234ec0210bd11a0e1fa8a98832b15040ca46818806107a33bc40b16e919ce0408ae28b5f157454144cb8aba132a1bcc36906f10df61b4837c86f70da41bd456b8ab215aa2b4c5590ad111062af84408ab7156c2d7438f86d60e3a09cc081027104c60408130826f020409b4135810204d21c4c36b07110e361b5838c82670204099409d80fe0272147c27f051d027e03f809e813301fc04c438b86d60e2a324c3231509021603e8084811301f4044408b80fa022a320c40b1671171e32485c68c3f192430f461d8c921872309c6ad0c25173632085cc8c0f190430345f38c8217ca318c6b70c61002635b8008838f1a740e346618d3a1a0a1e6c6bb0799197e35d86b88cbb1aec340463f8cee18fa2e4c6a50b91195e35286568c2b1ad430a45c58d6a171232dc6b50ce514be351852e87a319841e846338cbe0f42318c65d07a1185632d83d0853718cc14d46138c620a6a0e3c613038d171e30a81c68013171c00445cd8b9a00222e4c5c9001117162e2800890770ff403f8a968bbf00ac1c1439b86de0e6a1c9c36f072510be1b8842e87030db41c040ed851603b214ac287052915262a48a8687330dbc1cc439586de0e5224fc373093d0dfe1b6837e870b0db41c2438386da0e0a224c56508910f2620583c8812708a4108407b94ba01ec04989cc818710c423b407b8bbe29cc52e807b018601442048a9a8bd301f40a980e315aa) (q (ReplayFast.packedGroup 6 0x1d403981210696102c085cb2906822cf2032c20707de28040328a73108e29740858a2b006e081c01385d082170b245248037009601fc3fd839d0c9a29bc0128369124a24a4071817507fe2ddc2308601151a16742ff83d10cf2182c2f786751842101c5ff8c0f072a08ec11e803d087e18d424a86c90aea156a032c9cd140201041038037004e0b2452489271256059c2338c0f0bd611dc23d8431086e10f403280e1028e050c2bd833d032e14dc0858373002d01961038037004e1934537802500ca2b6c07d884f06f927365708a00909f0a342508b88908f081c42780368ff7081c01b8027124e2e4c53988470ff602d4351c3b10812012c1cb86a30729211e1f782068ff7211c3fd484f804e2732423cb9314e620c61b7846710711fee5008037172629cc10382c9149228ac0ba83b103222ddc418859d0bde1fec064808d17fe29744238259109d2e4e1038037004e2e4c6068a01016a30ae1f78167011d303610383ef040e01045c9864d14de00941648a4902ce119c60785eb15b63032614c2bb0ad12e4e5708a01081600dc5708a01040e2ca405a8045004e30a40808b929853081c5948b3d068202d40228027124e24ac1e2834b00e9309e05a8045004e2e4a570ca2b059229240ba83fd008202642f585ff16ed00de103802d006d263e1d783ba806f081c1f78037145617460b38b43040d00de57085d100a20b2452480e316ee180454685d90cf2182c01b839d077500de3268a6f004a0b24524898f022e03e421a8925125200dc02f45d1984e29ca147c5d1051d309e1648a490c9a29bc4c783a1007600945be85d715b617fc10383ef16ee28ac0b38467181b11dc218837895c3263c606800d001628041ff8a0115c229cc10383ef006a0b2452481170c9a29bc01289271256309c515816708ce2ab40a38173067a03442f685d900be0e7423b847b032e10dc21e857b088e14dc267839895c300d41648a490c9a29bc012820707fa0e845708b7d145617540b38a91155a05cc0684c0d840e0fbc4c78a0107fe309c6068a2a984f0b2452480e302ea2f0c0684c0d840e0b240b3808f181a0252612c65f0b0d303611180dc95c3007401a8b7d0bae17542ff8a9115c1301e21d83a707012e4626081d8939b0324118478b805e0fac21d83b90701189e0898076869707ec5c842e1825204841584207869629bc3138c0d139a301c5008207004600a4022820500ee044c090812905c111f61bb878a85c3081c1028467059229244e68af50bc219e40ac8029180e2804022892712560b84612801703b20f641ea82950c0610f42a780b3042a04ec23e42e1840e00a46038a01008a249c49584b3097e309c00b837105c1309e07582e18a6e0b843018214984b03840ec828d01ed30361a58a6f0592292451589cd029e008c04285dd151a2dde07186468c57180c0594627878a081a301c24716ed0d2e56b8206856f175c5c2811c840f301c500898f181a081c539817b80a20eea01cc17708c2180a01bc0370072045c07b8063056e0a3c313862b0c5e186c0bd81f1069606a2323c17708c204ca103c647139a0b2452481590076081a5fec15917f9308e1298b30983b0b7c0a4418d831e0632606cc0d131e0b2452489cd02b2273401d839d040d2ff65fe80849563077c55885ae906720cc0d54c11981e06ac30785ee980f27346038c11183a29ca610c11903520ad407b4c1d983a00cc1dd4c1f80aa0ac260ec2c914922bd41648a49183717745488c0f87fe303a570c17515c2026260ccc030bd5305e02083fd181d305602083fd02ea053c609c09915260212608c9cd00820ff41648a4915ea17745488c0f82f20262603c3af139a301c5394c0d875e29ca605c03500bd30265688084980f0104603839d0592292401083c516fa263a603c2c91492175c601cb8515e9081e1648a4900b2006c1038bfd8bc217645be4bb787e22eda2cac027018e023a164c005059216545e7c3f1046a00b404a4bb7845e02522cac595024a165460182c9124e24ac5db8a01017a01e410581fb17f92ede2ca8205139a00142ca8c03005212ec5e78bb700ee29bc025802303ae29cc10b8c0597e620ea601c3c50b2930060148b9297ff0ffc0be809c97fb2bcc0de4bfb817a102c1e48af316492fe605e804517ef102c57d4bf5810e2b46568837a97e717ac5c2808697e3038c0a9867297df0e3411c84c90a392f7e2338af68b2b2f7c2ca4bed8bee0f7a5c1c4bb17052e76250837a96c707ac03046b9899e13922d2c3ff1739165635c800507da28044c789cd0592249c49584bb176e169421b843d179a17ac5c28b15042e14542ca8b62979b0ffc35245a589760fb423b847f08ca118c2d28b638a6e2a0e267849e8d7327345008b63131e00145398bcd14e600145db86b9150629ba5e6c3ed07422f345374beb871a2fa6567883a96c70ebc5b14b8397622e0a5f3c46508ce2dba5f2cb15170e2c3a5f1c12703892f8610b808696c72d8c5008bdf800a2f76127809297b700ec00d85dd0bc2194c2ec864f071a0c0c1bd83790936077c265854717ab1a1c32e84a897070fb428685a50b2a17dc5c1853697830fb425b84af0bee11ec23b859515892da60a98a7696c729cc1ce89cd077229bc0028bb715070ff44c7803b00361a9454185eb0bda2b6c2ec8b6306f11ae601885fd898e) (ReplayFast.packedGroup 6 0x170a002c0050396166c5d881d28397072c1b085c28397072c23384650b7e170c0028215049231ec08f8b068bd3187c34541d398f617da002c1cb024a00140e98243874e21120e9c0050512085412782a7006231ca002c289042a093c10982a707ae00141218c5b18ba0eb40e98c728487001425081cb04860a241098215049e08e4089846708b60f5c2f488e1118e00941d2837b0ca2176c43f8033131e232a470c3f9006a2a742f585ed0bfe176443f88e101c62fc463387fb114d21fe1d2801f00bd17a610b8931119e23a400f817d01c617a463388b302aa08ac01b42438512084c10a824f0472072c233845b024a090a157c023010d090e10b886f10e60914071886918ce08ac0aa887e800b0a2410a824f04260a9c154828b03960f7400281251502323c02b401987f22a72002c2af0512084c10b8215049e090c11c82870396044c233845b07ae0f6c31c822518be076400c8b5115962a5c5778005119e23a4459815717b12bbe57788911182234c0438523185b0fdc19f4aef87f200d45778a9c952f21a4437824510e5232e01a803b11952396124824d0561224e0b6846d8b4611e2157c59f1905072e157816d08ce1194449824d16de072c237846d08d612fc10984e70392155a449c46708ca0abc0b6846f0b7e0852335c5050bcf199420a4505951a2a441ff8a9687771674335433f970a199c20a41cb87b6119c157816d067e11b461682150a0a072c109821708de11b40b5814b1906141411c83bb0bce22445ff45e788ce31ac4498bfe8777320c25083bb095e12e42fb88c70bce30221ddcc83186e0ffc2508239011217745488a8d153a00cc47283bb073a302423384af097223842fb48e588ce23945ff4c3784722f625ffc4af0bed2f665ff8c670bd6000c5ec45058aca11520e5c2af08de14140e54c09804630220e5c3db08ce0abc0b6833f185a084c10a81cb03a607341248bb10bee0b246398b8b89a20ebc27646818212005a0e5cc2d042a090c157816d0426085c2378c3707b6119c19f8b8b039607640058019176208e40b5846f0296119c1eb85f70b8611ac1a381b90d02324404585e50bba2be45488a8d1926234c46788c10a4609a2649c46719220f6c13c88e49923224c6358890839709240e58bb10bee31cc647c4d1075e13925c5c2af02da11bc61b8b8a98bf00a40ec4c37957a170a616c46708ca0abc0b6846f0b7f2dec61b85be867f093c10a8289067d0abe1578c2d055e2eae1128b2a872316742f1808a855f0e4423383dd055e323c157839108ce0f7462f8baa991f0cf45d5cbab03310abe2338391055e084c2668bae855f0abc266c361093f168c2e142af83a613341c884671916066415782a9175e085428b849f191b17dc2cd843d08f113361c884671916066415782a907b614642dc859b0999322e1a0833d0429322621e85f698bf0d0410a409f80820ff404f4391872211e421e8c5e990f00941bc4c85882a00946244c8387ae1432614c541185132061e2845698ff008c56f837898fb0fd420a4c7b87b631e62b185610a3131de0208035130931d601a806098df055c0444c6d80a60e5a62fc1bf18da0e44233846506c230dc1b281bd07b616e428e8561049231bc109863918ea127c2fb84e509ce01bc62f81cb075a31ca63ac5b90ac206f40e98c75176217da2e5c3690b9531d622b83dd160601a41d78c7387ba0aa402b8b0298e312242094c6f88f2119c2328361186e112c27684e5039a084a636c1bf06c2119c2328c37072211ac10a4c6b81c6319a634ca911075319e5e18bfe88d7145c2dc4391837e0f6c235859b0b6e14641c8845498cb055441b48e590762fc44724c6391a620ec49e4c61969601da62fc20501b10e462b1846307220aa4266c4cd0bed0e46224839108b130b62328467049e30b40df8c3716893176069868098b7100c20c4c598a46105a5d1cba30bb92a1e543813298af17843278379086211e223fc041071911e623c83d708fd00065c28a910002021262ac07300ea07941704c53880a106a628c0410715313e11782128c5b006c01a86a501322c3c02f832f01fa095c0ee862c8003000404c4c4d85b6084a625c03b071531265768378988f008c0424c4588ce0f7a621c2db028d067e29e8566823703f40cf811a98830cc42ad4c3f84a6062c0584c3d8766012c1dd4c3b873e104a61cc369074a172a61bc33316dd30d60288409015d15be2b7855a863f0c7c16542e382760b8a619c5230d0530c61fc841514e62a72427c07f02fa118442780988c3317845c2864f0c320dea617c24f01b930b65d78214956327343414231805a08c230cc03b0bae195402f8061071a0b0455844a983e218642544c2182ca3036233847697fb167c2e146198cba18625c9c4ff06f52df600e8b7c971329742094b29824e047c1584b11974617522e4c5c90bc12b865d1866494e717cc3374a6f82ea026252ec5db0cdd292601d8a2b80362ff2500c59f08e9273632b866892572b04043483986de20e2494c64b1522177a493c01100ed24962508b10840f0fbc3474037840e0fbc01b484f8be6198a423c01f07fa0e840688add06f500de10380370ff7052c34746c98af62dba31acadb06f5177e02083fd01311746223839485930f1403c4065877a177a01bc065040e00dc4958927008a009c3fd839d016a)))) (q (q (ReplayFast.packedGroup 6 0xe6a1ccc0f9073a0e6459088b6873315942b1839d008a0e641cf8b21115d06be0a68a7681f303e40d788b31aa622241d08d55127106be1ce83a5073e06bc43488851aab0dbc028802d160506be0d78b21115906be1b78d3681f334fc0d780f9171e0d3a6a0ca7f0742266a669c3ef0a5f059c34744f3930e0e8453344d39a8216442cd8ac5175d10d61f78cd2869f254c1d089d681f30e7459080f8851f094c12882e081f30e7469f81af1aaa27144ed89bb008a0fec6ab80f7936211840bb8081116222d41b48029040a01dc0898025029a038c67786010b3a2a3433c83d10c1603e407b84f109e606a421a84330a5e0d341a7828e83f707ec26984ec88db05a42364d57873a042e205810a9aab2c844eb45f583ee17d2085c10b040a353a0d7c3a51a7e0dd40d78b8f155d06be0d78d53873a2c861028b20835f0e7c69f839d06ea2b0c4ec89c30a4632b433385ff035e33bc4d741af9386148c656866f0c22125c0228029040a343c03b89cb02260d340ad81ae9aa30b6c107c225041d353e022802900ee353610280451a92352e1288b389a9304a4170818d1845198e2ff8cee891f05dc230848e8c0f020423086630c0e33ba6a3c22b189935160b38d4388ce05126a0c3ef02ce3222691c0811a4534fe1ce817a9a7b166c29b4d3b80a210241ca8443088e042c1cb84d50052081435d807701da04a40c68603166120c616d8192827b0cf409e81928217011405a8027021517de1f788308b53322423b85a90bed322623d8c8908f134e60ae81ac9a6f01140148b029a6b0a1c0ed4d3391f6222408b806296c700cc5b18cb887af0f5c289439b8ac61594028839a9a6306140a24d2f804634b649584149a570e941cf897a9a53158c1cd4bed87da2fb2693ccef12e134961fb8d2388c2185209ac46102ee04d2690c28b0512051a5cfcb9f1679347e1cf841496f30e7c63e420182ca06145bc8aac80e308040384d1d8aa60b2a68dc15301092c260b48b08976b084c5da82109a332e143338cac9a2f10c45004cad892e32b2681c3ed1a05345600781d4978f2bcc5e34aed80460e7c5768c7c909f0ffc4274439877210e256ac3f915a9325e64b81909a270fbc622424588c209120e9c15303a52a060128a809a2314f42b44c6f843e31ba639c2a718e5171e14185c6838f0a0c0e3419584fe065223fc3fd08fd343e1128c4c987f102c61f423387de08ca589c31516250e060178380870b0fac1c2431f8a9e0c7a686c22d0dbd342e57684148dbf0fb436f4aed95da0dea5dcc3ed177134261e284ee9a0f0fb42cf846702ca11ea682c1871619340e2d585149a03081403c45c9850a0a0c01185c9188d0d0e1a185188187328c0618c4699ff0e744224cfd87f20da403f8285050600d41d2801f082a17343374cfb807621fa67cc3f50746327a629c3e318a5106e1f1841a99ef0b8403b4ac9808a02f456443bb99d20eec6774cf5877e331a5aac03516a933ce028898e99d30fdc6744cf1806a303a33fc3710cfd33be0a68b7687c3331441d43b7876e13041f04ced88ce05945a34ceb87d20e7425c8382980f0f9c6034c0d8c9619443278a910bb619a454e806104ba10525d7c3ef181904fe09f8bae99d3125c2094ce787fe0262672c431194530460bc8c10813f038c04f4ce38ae61622670c5550595337e161856899bb04340cc4cdb8a7615a2321c6430d86156a309c5a308f50ade00d8035056e018201fc4a1181100f601e803f0c252fbe1fe8bee9627155455e46df8b56144a339c6df002d108e0658422813f05f43398a8b013d0b4616882b082632c4c134400382ea053c04e85eb170a17fc04280030261336601482910402075266bca710432275266ac22b0c3d08ce0b7823299a7059c04a4cd1873a00a4102812500ee115c22c8047199f10a42244cbb816a08141e28cba986f30dc2534ccd965a021a0f4c1f709aa07a2621c4671885332e2cd8cbe961b119c0b48b0c9993014400b4cc7818a314a662c2390d21179e54885e6998705545e2cbc5174f0ffc5d34233805a08ca5abc0bb16ad08ce119809499830fbc4704cbf8b2214da659c03b074632cc341420b841601e265ec04b00e91a4e11186929977009c022807496232c4402f4cb98016075a65bc04b072d32d61fc8035082a32ce52e806099630e8c3418a5d0605108e0138422966b0fbc0b38b34830703a40c18142995f08941084cad87ee105a655c51508f62ffe2628bfe96ff08a410943e187c22dfa654c4bb194f0fc4652c2350a212fbe0208a910ca62fbc54e4293852614da62ac34d04d52cf600f83a506f1042e59e810b18a9328e011837886ff0ee421d837e87e7126c27983f30d7d32861f18418883710041d5841a993f00ec1c64c9d843a021a061c14b0185326e569808494030fb45004c9987522dfa64bc0e9192b322c0cb4c1f80a6307a1c0c3eb070130360b38c0c992710fc5cc415782ae14121c2c02f0709324601a83f917132e2402f4c8f820a1142641cabf0ad12f865c28be098f709c41084ae795ce021262fc14f188d317602884090729314613b84ee986f19743544bd9874a104a5a8c3af09dd2bbe1fe8c50952f0fe42094a8182be0212470c02d1013089c048437f87ce0dfa30fc3ef02de02522dfc809081e201a1c8c035162201820e9c0e300420e4409b41cb8b36) (q (ReplayFast.packedGroup 6 0x145c273463399e6266207cc06d084a03e22e6c44908ad109605b8b1b00162fda105c3c5159103e603680f9074a0e7c1054317824a26ca105c39d06ea05ec1ce8aaf115e22b409cc0bd024a082a07cc0f900da04e44e383f7062e33cc4e1840b084a192c3298c9319f1109667989c307ee007c44f88a3167a0dec21884f7176210944d5818502ca2c7423c80eb199510961b4808108c2348c31985d50cae226a18bc31719e6270a18bc01f138e228444e8369082a32cc21286670cca19a40f58d2315b617644d58b3d06f633ec0c28165163a10c4250811308f206fc006831703b1082e1058bfa827303e40368bf9129503e607c806d0b9a04e41fb801f0a46105433485d90cce2b6c1bd84a100222d8c29a824f044a2a6a09cc3f70271219e20a86650cce2b6c59e84310cd21764329889a8c5706140b28b9b016504e629184150cce2b6c59e84310cca194c2ff824f08160d4c0578173030a06cc3158cf3135e11840718b1f027118ae3158c4a84f3102413c45cd917622e42e68011009a013c29a8b070b8617042d18b7b168920f656d8653167a312c218862b887e11522e6c24f0b9911be0dc846f0b85188e128840b031202945838623038a11be0e584730b2211bc41e45cd881610461a980af030a06d41acc5c30b82168c5bd8214863f044c18f41c3844a2dea07ccc0112aa21a4436806d01f2173402781c3187e2ca20e1c5cd009e01340368c0112aa03e4434886d08222bcc158835903851046600806d12aa173407c8523082114d60c28b1c882301444a8803307ee102c100894708c2038c29a864b0c9e2a343298669071610442448b3b027114d614f8051009a002c0128c8706f610c4250820303b211541488b45089214d45b745cd80da30044aa80f917ed10ce0b281bc863f0ebc22c41b782962e6a07cc02507ee148c433886b06d2105433386650cde2b6c3298c8706f6151c21981b7002200cc02880a1163a25444a3838d0102118407185cd03c203e20dbc3f70a4610543338adb190e10c4434886d063e06dc0d98127023e2e6c315431f804a0fdc29184150cce2b6c1bd8c8708620fdc29184150cca194c434886d063e093c57f81f716cb2ce457f431f99e62544250820308aa10fc5b283888247338418f847480e300a4091807098032fe40364a8f987e0f245478c0080db2e3c03643f382ee05440d441378dca0dea07cc3690ca618541f9838c81ef0b5409b406d81ee01b406f8c2701f133de2fa84e6984f0fec6a640f981ee01b44a980df01f2309c2ea865319ee35365d289d699ef327c2058c938992093c28e4c2781f203dc0368953184e2df44dd4c27806600ec4c789d695f7102c0198afa81ef2e3c07b4bd599e629a25ccc06116cf12844e6c4c903d6139a31dc4a10c75253659e8cfb08622e62249c55f0925226e6258c9319f504f601d813c884b00ec212489987ea00ec64f8061112b07b412346e5894216d231dc1eb0b6b00b411381d68ae303bc2e2428187160e24021824789362f5426540f780da03e4123839b10da226c45d88a3115e30cc01d80f6848f01b4140894b136a03e412384091386148601d850781ee33a2123c281136a01b44a588a1113a091c06f80f90792093c61a80af1662270c019850719d210961fa801f0cce19943348adb0ca6176459e837b193e312c030854703be10941f9450787ea33a400f83690cce199456d86530b6a0dec64f820316cd0e660408d248503091c03680df01f20e644a4824f003e226444a840b0a460da461a80af1372002c61983f51966199c33281eb03da0a0456d8653167a0dec64f8c4b0a8e128425185af084a075c34383f3042e0f3428385710dca18c21ccc24f00da037c20582470a4603e461a80af166200cc5958215042e08940d384150cd217645be866f0c22199c56d863b05aa05cc67b894c8497089414881da848f102c4e3806d137a037c07c824f165602bc61a8225006627640d3851d09920e344e68ce8827b1a0c07bc6690bb22df2036c06d081615842b1824f0a4101b609e806d048e2712036c247027a22cc1cc8029008a01b41e28a9480db04f412589d707f622cc4dd804508162a640368d4d01ed2a6602289b380520f1454c424b827a32ec4ed4247984e1a4402280b5004e04a4090824b048e0ac411389b29a9f03a400b4b05850e07624d9cb05012104f665d813c879f2afc2b541af808a2dc209ec24f081604f44de8d5313b222e402280f906a605cc1028b391aae0f3c67486670bfe0f146a781af1365355e102802907ea22e4022836919d2199469189b3031e189a67bc34d1aad04f6127813c8b6b227c0c68d23135504f609e89b501f233a43338adb040a011467b413d827a0fd42918d1f0cca194c3338adb040a03e41e283f5004a321c1bd8431094213ac26485b5071133de1a98b3919ed355e643815b16d72dac1804cf7840a00a402283c500ee00941bd84a103b20a1c64582e0827b093c09e46a184361a82313c3c519ed04f66a989b90a4601141a98173195a2cac10b82251396102c1028029115a26e402283c51a9e189c4d74107820e04f262ac1771aad189e33786110cda2be41a68c5502a207ac31381a89ab3056c34b4d5782a21a5a6aac6651959354e1b78d3707330ec469d40f981f20e641cd8a7711160e8449d4a77874a0e7c443439b8812) (ReplayFast.packedGroup 6 0x72c03680330152066c10e81390086025c10a8b2b044a0b5401b81a701de004429a81d3026503be03e836902be17240118c9d0bc217642ee865b151a179431f821d0b9631fc587805f0946049c0f781ed022a03bc07a81c706020c1436386090cf60d242c2855b04fa126414d818109250a3e127821d042a0b54008853512e2074e23081d285030e8418141fb849e102c20880a8824f15c402f40a98152010c09c81cb00da008c64e85e10bb21774546808301be049c0f581fb0742294c08b8afb00b907ee10180df0792102c4be888b111207ec59880ad04a601342fa41fb91120a3a093c0a9008604e40e5806d004632742f1860f0bc2176404180df024e0e84529811702b22fdc019805d049e294c2058b3102e606a412d82671019049e0118c9d0bc6183c2f0864f0bca18fc041821d12fa0564093837d049e25f42058b3102e60854595822505aa00dc1a68b6a824f0e7409340a9839601b40218139043a172c2518c7f0046020c06f836917ee32742f085d90bba2a3404180df0792102c019804d015207ac1018b0f1a6625f4445828f184617d2054c0330016128464e85e10bb217743298a8d0bca18fc041840b00fa32e40ec81fb00be03bc07985c516c232742f085d90066017c08a8b0f03da07bc5be88fd11f20a342f2863f043a02a410a8225038e0b5401b829b06920c020fdc00b03b20a3414380330106037c1e4840b043a25f4140815916620a3c148803703f62d12147c88b031a349a140c99709ce21ac26485b9071a168c0d341fb869a2c8a0e5c139008601b46a0899b14fe008c66683fb17b504e65fc813883670f140c541398c0204e2075c14f193603aa09cc1b3008601b4022813911fe23ec54c828f06a6048409488ff11f6087402281730d6e28640c7818d0696352a0d9c1af027206cc0368159078a01140c580a500da008c64e85e30c1e05cc0898121008606a41a3834d006e35440c983450b4616f20d9c3c5036504e60368043078a04e20a4c467029104e64a1894114ae042c01c8a3881d7053c323404380860e941cf80eb027233cc4c2413999e603ac021839f073a245c48a813900da010c1cf80eb165a0e7401180870bba2a3451f8915122e042c6778a2081d7010c1cf83a501d6148c3198043073a03e41408043073a102c0e5812503662c920e5c06d0046010c1cf80eb0a4633342f1860f073a07ec205840f0106072c5b042018ad60b5c2ad41cb82e606cc52a840b127e24f404181131a9206ac0a78a368367320422c810d199d03ae0218d3f00da008c02183a5073a0e7c07580f9133232742f28af9043a221453b8bb1039606cc008804d009e14d45838358839708e4128825304d22ca41a384590c4606fc23885c28367102c05780b3168206d40d981cb158a1162075ccf3040201b401180eb193a2e143338043195a34aa100c20105030dbc69b8043073a0e6c69d420180da03ac021839f073a080447a88f7008a26cc0fd867705c108060118d191939049e25084ee81d7010c1cf806d00462cb40438b850cce33cc6568a54808701b41a7812704020a0424a804307ee2cb40118087187213dc30c8cf300fa0da42ee861508b6008c48b89151762349451081651a6214d462b857b01d634f2021cb2d19e60fdc4c2887d10f2008c03e83690b96021c63f8aeb094a128c27b85dd0c2a194c213845f09020f341c583890d0e010c26544958c0a01b2237c92b18f90a064c4828117a91116240861485032cb401180870bba178432985d90c9e33e41818b6706f50806093834f00da020c06f8ba5165a008c0438b850cce008c1fb82010c3233a451f420199d225d2093c06d004613ec093412d82da11e2093ccf30c8201b41a78281165a102c011808718fe17742f084310ca6196c2ec864f06f6151c44c893f127a0fdc0938c3f07922f1c1008b2905420d8c51b845516021704230843f02e616b424a4127927a24fc01180870bc2193c1bd84a10bb231fc218812d0226049c0dd806310fe17040f5803310d62d92096cbb1127a24fc222812d030a18ac0088b1c888b115420580a504a211bc0df8479160e166c2c884450a6d0a06446888f13322cb41fa8023010e31fc2ee85e10862194c327837b0a8e0a0421f8455023e19dc59485f5009e352a436c0f319f519061a7806d165a33cc011808718fe17742f08b850ca61764327866706f6151c320889919d22952320cce912fd181659683f71a5d18061d8839b06de34dc69d434f80da2cb42e584a1069d0626011818889f7148c6168c9c869f0f1410284ee8417008c5768c7d0942199c5f081d6831700a454a4189810a02865c2866719d101b60368425014104ce4b883a119e628d207cc0291591028607c80a100da2fe4679834e815706145b9853481430284016806d1636028607c806d13b60284127800b001a06240558133041506260058185136204cc20580ae826702f44a98cf30266275a050c24f00da028420580b1030a04b610a818b0421028607c806d19e6275c0c480110142082c09683d1968a062c595420b963a26c20c5c2250c81062607c806d13b6082c4a9840b026626c40c28afc82670fec00f8461049e020445b88b306d20d4c0b9818b031206d40d985f516ca0b4c1468291006e2cb4071815502661814300859d042a18fc32783d105aa0c1427d837a90d7))) (q (ReplayFast.packedGroup 6 0x2c9a045c01b011504060ba85de815b040408180ac815f02bc1a080ac821309841a840ed885604240764495806a339a229c039126111065588cf887d30fe435242a790320a020d2c28b06de3322015c4410055039e218869c80af04941e28452805700e402b888d00562cdc45c402b805624d4011840d00ae223409a88d307f2204440a80870bba2a440734135817e010a02bc135005624d41e3840d0086015c46985dd07f220442d64135834a04d448f41a5805624d400f83a5081a0a1c12a804311a60fe401a8811153a17ac2f68adb0bb20dec63a84a103d62e3202bc8b9102a2c52015c02b034a20441fc809700620a9c15483e707d2223401a8a9d0bd6301c21d8b8500ae31cc23b863d0296047445c43e9805606944088097006200e459b84d91172318c01085eb170a2054043438382ca191a0d2c02b0062019404b836d054e0aa414580170706015a015c0310056234c0d2806510dd06960d286ab1121069667581a507070fa41c141a591960692015c0310bfa00aa0d2c81517ca07ac0d2444185122dfa0d2c287098e0762015c03106da0a2c00b8051127a00ac4468033034a085c22082271171110600d8440834b0a1c0d2444187ea0e8c043838b8bba178432985d90716017c1dc843f0226115a1c1c4b907520e0a213c153084e2da2159c2a90891068615986668073068401c41a58982076a0d0c289168900e64088813101e1af410b80391172240c46983f901ce17ac5c2849481cf234c63186a5187a223201cc039117a110435e821701cd00e601c86bd042e148c22081a1034a1af4350822511890696601862083430fe40d28ad5013a17945c28af90cce09a40d08416834b17ac2f88a91170a2be4332808904d2069420b44418072148c407889711220fe422085769057102c598481d80463024043814b18ad206e00f887c9033225467c4815842e1af2409c813045a1af2409c03904aa0a9414e836717f920461448bac901f0a2431c413d874604f235ec28904251aae1448c4e8c7b0db40178b028003199c00086648bf70a2414581488aef0274248ca911aa911060bc88908283065c0a04135805a088c44c40eb850e2e42073c2a505520a241458197048a052446b4039878e00e2072c0e511020e8c49640e5874a17ea003c46102ee125c1fb801b01d6053c00380e701ca04742ee85e3170a2a3432d8d230c1e199c09a848f092215dc0d68ce90646156c1d186c50c7a1102324c02115cd1366145836f16e9064e0b3864680570114015403991de00e40c9849709b116262a28ce289b30a9414e836705ca0a1c40881951051064e4778039032616244858289050e125c40a88110d5615cc2a284d90c911aae2d1882a8b13242c14482871026203c2d1881d0ae615142c486bd0d5630a440d419391de00e40c984971031064e4778039092e0a24143881505ce204201cc83f11de125c01c816f0c8e236c0a681928c8f119c690419391de0a9415488db032605dc41a403991de20fc206889f10820fb4323803911b520fe4778497107d210606d80df00862b5c488483f92160a9414e8367081a0a24143883f10c621943c482f105de210c450885a907f0a24143883f10c21ddc17d82f91082228442b483f850e0b9c17582e910aa20fc3b288a1811a036c69b80de8797010c1f880270795227625b8bec9137154c29b44ab8cc212aa44cc1ff03f9223e354856690db199c3348b8515b6176408e886d1679221626083b909dd21fe283895490fb00ec1cf86670cca19a456d86530bb20dec5cc8cf88a0f00ec1cf85068ceb05dc67784610ce921e61d08a4890d7119c500480d877e314a343c2c303e11256010849480570db40158b028ceb17fc33a84908cf70f0462946478b562c222dfc5bf101519060ac8153142d18fe0af815312d518d601a8b7c8b93008c2e480868c670fd461d450f842e2ee201fc3ed0a1e0f5c01f847a8b93178432785c906f518ae5ac8bb48a37100428d462382ee279230cc4cf17d9185601180870b0b2e1433385dd0ca62a442c28a968c132a443298584807f052c01f460587660e52300cc090b931284684419d833a068c16b427b8c6a09ea2d6ca910d49161657784890bbd088619c851e83fb0a1c0ea40bf83fa02fc110449f8ac613b2120c35f093d088612082208ae305a462144d78802135a28dc3ad083113ee01a8a2a89e707ac1df84ee89af0eb4650449582b2022a249c6530bb9013e0278b38884f2b4c08e441f81422bd2208cadb17390f360f58b50871b040409543598ca6312a1a7c3ff0c290d2611c8d50861f12cc5414305861e084a180c0e301ed0b5e01a8b108537158428d427b8bae17ac3164221844209ea147c3af104109f6011837b09422c2a0fdcb15170e302a0e9c4a117e9072e2b085c0838f0fe469641a78472319a0c0c407087a10dc28f851d0b62135c29b413998921052099c3b31979049e26884ec81872e1456d80c2822b0f641ea841e821710f456240ef87c6316a054c205161501b602280bd151d010e6798b2d00da010c05480ef14ce2fe427989870046021c1fd861881df2cb4085824f01dd042e036804301522904019804509e628ac4c340ef881601b404180af01be010c0548a4100da0f1401180870bba2a3448d891919de042c51140a999e602a403681cb0272010c0fd828f049e) (q (ReplayFast.packedGroup 6 0x18ac028841b006e0e940a789bf01aa04644f940d580a2106c01b83a5022e007c0db405181aa2964028878b137d035602889bf030202d44f980c71476035401b82d714b60e7c29a42d7987a060606a803707ee01444df898107920e9400f8a5b080a28ec05b89f303022ebc50e817d063e0b5a0c0c4051476260402889bf016e27cc01a80d50792296c01b890f121610c459e864b1522006411c8180880b03541e48a5b130200dc02889bf0336037408cc40906de0e941f783bb188a287206ac051137e033c0658a3b1302204c52c846905a1014606a8ad700a1035604189810232101452c84c513e6035467684c783562872262c81102332604041803701be03643248a5907920d041d28a5b0812046450e8153098910164c0808307c6131c06a84051595131e06280c280a3014406980c1147627cc26b8a5b0082123e60d8af480a32964011803700a2296c263839f017a27cc092867506f6185425082171366081465c405194b200dc1fb8083121e242c1d883171476036c24b8af5008631742ee843f0cb6123c0288a1d087a21aa324cad7006e260406f80d9137e00843248ced143a11841ac859514b605cc35a4649937e21141fb839d0c92054c6768a1c898f29641cf840d0106036c52c804307da28ec06f8ce90cce2e142ff84c715ea26fa263c027016a131c0478a1d02962dda35ec3af0772296c1e48a588c5730f44c0403d86d200f230ccd07143a11840be859480a30dbc02184090c32014227dc3a30c91131660484b589422f5a061c9bf13e606ac50e80c30bc2193c1f18c21086211a465140c38356287400d803507fe021c10b83e308ce11a406185eb04122a72234c3a109ae296a1c8c02317e6303a168c14f137e007c1688a5b07222d5c4f9439187f60e42168c14f137e007c16889f307fe0e42168c0bb0835053e5248a5b09ae292452d814f09f627ca0a7c03706de010c2048189029e0b421e4c3c9006e260425a868308d226fc0b580370742007c01d836b121e242c262867513e6010c283cbc117ad13161bc837b086212845d78bd7143a026402184f7109e27ca25ac981103600da234c03710da00dc1fa83a1003e00ec487890d1216242463e84690bae195402f8c4b022610fc25a865116920214043814b042e026c4f9804317822f2a25ac6bd08621152234cb8515b6021c45b86bd06f6287421884ff18420fb404c43c9930228ec2838036845308a45bf85110a26131425a862b0af619fc29b846907bd0b465ef8a1c815f007c5688b14815b01041fe889c80eb009c05a809080e7102c02283c900e601d405780ad05a119d61fc864b0c9e2a4432986690bbe31c457745418a8230a461286a88c0f2dec109459d8b022ed2294c55b0a521a6c3634575829e14142ee8c5e8a6b010445d41ab97e22a2c5d34175807620fa08cc3ed08ce14d400a83de807b05d41fc80e3029a125c67785050c0e19d4633859d0c1615d419885ef035631046078119007a1b122c6c3f9004a0214324858b8c1217721a9c07900ea0124170425384a60d4a12bc1dd04ae07c2295c58b0a561632424c85d1092121c426485d8912122c42e48bb99d229cc6074279808609e455348b9805e08bc5db8aa302d60372248c491181d20ce0bb88328b130bcc2c448b78042346a351c1a50d45013e0fb804e915f092459c48ad83ee2ce242bc0131a2509e605d885681d700c4075405180a209e2451c2c319b52286015894081370ff404d4099813200dc1df8099006e0f8c04c8c5b006d0e460bc811705ad0e2e2d88518813302645388243013229c41c5878b139d0e2e1c88a7507ea026453888a113220e8c00d803b07160472450c09915ae29c21c8c09914e20e440a98a2c8723052c5d04099881a02644c883c7072102660128099187a29d218bc04b062d026620681350132280a25cc3f9006a2b845ec41b787f205e416b4099873e01041fc88a11876199c3328b8515b62a441bc809908622fbc1e98c0f02fa292c51684b9139e06dc62348a19142125c52548a1878a0e7c0928c8108b210fc2188bbd15dd227628f8519047213245f5439194be00dc0218a03113a0e4453a489d806e010c50183cd874a007c01a889d0bd617b456d85d906f6018425083cc913b0064208c23903f10e4601a83a5003e227467c83910cce199456d8a9106f60de400c85470476091a1c8c01f074a227467c84c907f2312c61d848901a20e442f581eb0822139a44ec0350cb2195c2ed85f30cd2018400c825d0d050d661d183fb08c2346c2ca85dd09120d6244cc3c9187e2f1a419ccef092e053408b8832912f0d8c5f14895873e1852448c023073e11ba446c04b031521f61e28d00877b0ef45934865826a02d45524863878a13b2430c4af1139216e25d84e690af02e40214855882a29746054843899207ac1dc84ec90830f1c02140b1881602c241fc3f507462e2241ac227084504fe2018aca81632fdc127801307be02c409f821490330f8c67a4813876a2c9a408c40516b9014e02980e9072a043455646bd873e328a355c22504251a765678aee8cf7287c0be89f48c7b003400880748c43274402089a08bfb008c5df837c8787034c1e145f182e624a22d6c0c10cf516560108b6915a6346a2bbc15915762bd2263c0b5166912e60b0859487af167c1eb847a8683010c06c4103873a) (ReplayFast.packedGroup 6 0xe7c0c68a55040a012c2da8b331a3a01da0c6c97f14ae03741d28aa314a103de1d0851b14a9020e0188233137900c610e82190a1e02640418031015300a405440318a1e087410c80990106085c4bf80f714aa00c45288209004206340068571024e054c04285dd16562a4441d89f0831b240c483824b161607ac0fb82810bae17545c28a91188e20ec0a989f1024e06345864031843a143c4bf82170432026404180f714aa00ec01883b71616295c0f583a319620c0c12c85d515222cac00c89f081ef240c483836f0d56343c16a82d9024e054c07b8a5100620ea464c824b16160f4c60f85f5021e0e5207bcc470bba2a342614083843a143c04180f7076e294207bc217043a143c10c8099010603dc687812681ef054c2508023188e1784327837d0862177454683e301ee11dc22d84670d560c0409340f782d2049c07181a508ea116c07b86aa834b0c441094083894208742878901120a095452b84c114a2010c04189f104f625fa041c21d0a1e00a452b84a1010609540118043079227c4102813314aa0e7c576804106f609640d2427b87f2008c1d2827a85bb0b743554401842e2f2a1cbc54f0529049e1cb83c71422049c10b83bd1436086c1198a12877b2dfc04983f1179e12ec19d841d0a290e5e0938217078e28444d4821d0432286c36f8a128387015426d8396827f089c03a4127827e2854093878b1351049e0938a17027e28541db8a190386259c1d1803b00361b040f58884827f049c50b81c312ce0f1c508801f07420ef44d48c7f098a021c0f685dd0bc2194c327837b0a8e100426b813f1431135e1238cf8827f100450d83ed027d10061de89a9078e28440e18967003e021c5c28667024e285c6198a1907421784327837b094213cc26243bd878e0ef44ee8ca9044e09e21dec127142e070c4b383a1003e00ec1f085eb0bda2a4456d85d90cae199403081eb077a286c25d85b4877b070c4b38127142e0ff41d08c9f09920f1c508801f007601840f58c3314320dec25083bf09d10eb62d680428387070c0938a17106a0ef450a83c71422286443283f513ba0f8454886651a3e148c6548a1a83870eb44d481c315ae28520e1c127142e0f1c50881c31432148c44841c38046049c50b85ad080627746028239042a08440e1851e875b2eec50d4127987a136426b8127075e259c1e38a19164e285402183a501ba089c403412788020eb446c88d709a231b409383430be9135e4d484d709d514fe0e684e489d7259c26c8a1b00362864275853f074a193450a453f878e284429181c702f62772275c3c71422286c50c8523073a0ea40e38a150086277226cc8d911ae101c5c144c7898e0dec2508ca4898f0e7c33a449587de08c21ebc14b042e0fb41eb434f80fe0d3a234c7e30fde099c3f4406780ce037a052c13b014a0642087c10f0d01107618886c8851702e411841a595ba00620a0c035109d03ae1e380c081972a4c24a40c18512030431c889e8183030448c802b09ea05044608043122200c4065887b034a24541d1803b01d506960d28141118106960608919005613d402181a5006224420a0c0c11232203c44f80cb10f600e41c1853e81d70a1c07584c103d6076c10b8be481970a2c35d89150052030448c8289050e081423480eb03aa12844888217073e00941bd8651169218e426340c1880603041f1841d09d60f0443d40c189d621ec014859511de136448a83b712220a9415482890516032c060889f1182008c60a804111b6303c0a085eb02962eca2cac4eb078621ea275c3b71222203c44f859511de21e42754595901e227c40c8383118214fe0d588da89f701041c844eb89ae2452263c087113d13165718b87050111a60148b04884f30a4354865f0b1103f619780fd0c5d106e24b8576880b008c56f837c87970f5423d41f391460b0c0f943c981be04d406d43b5833e19c424c43a787ca02521c0c3f910a9079e0218a64816713bc0f384e480cf036c03380b286b30e94697432b8dce1b4c12e86ce825f0cac097431f85ee338a16bc70b002d0b463828016859301ac27541fb82be01420dbc3d507ba11da0c4c1dd0d0e0b0c29f8c82830b2d7c01b41818ac216e20a4c14902e1053e343853b157e159a06ac01d03f5030e66b821b043a2722028c05101aa28ec0618a591556030c52c81811302035451d89bf0036061401b83f719da28740d5846102a627cc0a78a5b06b213ea0c2c0c314b20f9c4df81811302035451d8ced076a331c50e81ab13e5053e0c0898101aa28ec0288a8502e606142138a1c8187030c4df80d5147601440168b188187060406a8a3b00a2030c1e48a5b029e06044c084c7030226040618037074a062404c83f7003e035451d805102ca1af45aa87eb170a2b6c58a8ca306f603cc27f88548313035430c8a3a8187020c0c0898101aa28ec06180511019060610280d51476014409282c8829f27cc5428173030a287423085948233115c224842908b1035606a8a5b0c9a296408c8037073e053c29a89f2829f01443268a5901aa296c08c83c9029e0f2c4df414f81aa296c3268a59023200dc1cf81590311046608c83e300a22a7a08cc64d14b20e7408c83c105a2260208cc64d14b2035452d83c507910356028841b006e035452c843b15ae0e9c1c08981137e125c08b857702e605e454289f281ab))))) (q (q (q (ReplayFast.packedGroup 6 0x98c35486d10cbe165c18485890dad165e0e786cf0dd213ac37586d50b2e1b9c13186d10656083436b85730a82148c08a80368b2f13ac0e786cf0dce098c368832b0daa1bac179820d0dad13ae0e786cf0dd61ba436a8c290d4e1b0c275814e8b2b077c343458f808627022a1c39f130d14a636786e704ce1b620e7c6eb039e150c294458d8b1a13f43de81950ecd16363b581950f8d14a60e785290dd515be3a482fd0ed5150e0e685448a531b9c28086d085af003c009801505ae13f4386429786e60dc4143889a839f1bac14b81cd039e1ba436886d505fa0652235c5610b750a5e29486eb0dc211ac2a186e315121ba4123865d052e1aa42b545458dc213f4373429386e6003c1b881db1a6a0a4a294c6eb0026003c00a86730dd214ec37383d90a3a138426f85670db61b84357840f09fa1a6c292451b881e149228ac37306e2159429b844b0aad143e16285688a0f151429d876c8a0727d41cf89f889e70dc41b78310886f10bc3a684370e9110be217850109fe1efa275c29909a615bc37644d383ba077c36985170dc50ef624487ac86630cc429441b180fa134a0b6c16d0c2502960d880a4875b089c1de4251817e0eb20f4c02306f502ee17b80ba809f0944027405580aa07a20e1c4070385026e00d809a84170e7c10544d387ea2c5a0c9c19309a513a602180dc89b709d4108447d88fa1e8a26cc17d024d135e0078013002a1c240dc867289831c6c1bb871488fb0ddc3d744638f760ddc3d2445b815227240aa89ac84430f6419a8220886f13f43a2442387aa003c211442f8f76140c3e44307860e084a211c09503720242210c00f00262ada20ec00f09760762201c02b12610fc62b085790cfd0fb600d83a3162a2e1404d43e58d12132a1f1c3c501bd098613282610f36138c398435788fa1e1a177c2ef0e760bf43c042ef85de0bcc3a641ed83da07bc00f812f06f601041fc8523186633f42208c310cca15742d7823d15221a2c1ab80d087870e7c1fe802306f231fc09c864b04b231a21e0c39f0b190b4e59482d28757008c10c8ba3010d0e5602586048017002c0068443085e0f6c1ca437d85763442192c2bf1a2219141924345866a09c419fc1bb165d0cf60af89b6866f089466c4333808e353a18ac315157904ee09d833d083909ce166827306cd0c961928350858f0b1c1898366861f0cfc044418d815226dc0a689ac825b26d429189bc81ff093c41540ef915e189a069c5730a8103162b284568153052c0ac8153024e063406280a90c7e25c42d180d310ea21cc077850712e503be1e3896910ea21cc291821d112211e44b7843d086e0b7418740d392da10ec09640a9818a05640a9812702be052c054803701a623ac47483f115ae28c402180ee815302a4069c15902a603fc09340a9818a05640a9812702be052c069822d0666010c054809901df168c1b08125078a115c56385bd068a3372054c0210a46087464e88910bc2193c09283c508b210c41be84a101de02a4514433382b2054c093815f15ae13345134311821a112215ecc9d15823162116c15302b2049c0af8229899a0142077c04b1365034e0ac8153024e057c0a580d301de2b5c51340ef8296057c0a98159024e034c2d58ad7045a238c27a802b07da32aa069c0d311be13d401583ed024a0f145e080ef14522a0c2cf8c8881df237c27a802b073e2e0463f8217179208a2069c4f500560fb42d583c503a611ec1cf83db07ba034c473831081a70fb42d5847b07b60e0419940c5831a05640a981270042052c15e83c301a610840628c9d12ae177420180ef073a0eac5f7896e81a7034c09283c1175216b40e2833719ba115a1e1c15902a6049c0c683c3078e25a215ec15902a6049c1e183e302a606340a588730c7e21d41f28972831b06340ac8153024e057c1d38037112623ac474843d086e2ec415e43f187da0f962d583e508f60dcc1ed831087cb32242d484370b250e9e1df80ee870b159422843818aca158c1c94311845a2bdc1818d0281e70e040798138834b21b4341418d82a600840af814b070a06941f28099074e289c1d2818d078e27841888a1c87cb054c0af83850296237446f8506834b0e9c51383e5034a02621f2c3c70a4628721d3c8dd11be2d1c2318465074d0ede291802a874f2e541bf438582b2054c266812686670fb42d58bc1150632220e9c3ed03a50c4610e81c6861f0c3c29b429f85420a7c0cb430387b62182180c333066a0852104c3d5046e082428942bd85ba14da13dc3d507b22b2a13cc37306e20f6425f84dd071614da125cb590a6d08be2c785990cfd08262cb85a70cfd07de1178b2a83a7008c2d586df0a1a085c0e941a5874a00fe2cf803f042e12d440e418d881a2102097c03507f2007c1d28c0c82130fc41ef40f7857a042205dc573025d020e0c68a51004a085c01889bd010602ec12a827901ee00b40d2837b09420fbc2da8091040a03720d2c217006226f404180bb14ae09540c68a5104f227c41fc80f70c9619443278a910bb619a420a826304b231d441d897f187a29520c6c083006226f40168217098216d41c281db04062f4205dc0f7154e02ec01683a707ca1a44201824d0c72063452a8be7107106364f880ad02ce181a07bc255031a108c1f2897f076e03dc528418d873a06345938a50831b295c1ce802d04f2) (ReplayFast.packedGroup 6 0x4143a0820d0ead0a261ec83d50832019c05d836d06e20dbc15484ef08920a2401c8af101c90a2605d811506de24e41d0888900d6115a132c2090ac215e40a7806701761d9c3b583770ec6134c075825f09ca145c3a842098ac215e40a782090b6e1d7a0a7c37306e2053a104c0670176082426985b706ad082605d806707aa0f6414485b708321e243b8878d06ae103c163406780ce099410485b70f19082603382d1051209943be85610af20a5c3b582a104110996104806705a203ac2b08579052e0f541ec828d04ce099420c83b705de1ce40e6872685df02ec1b7828912720e84444819505ce0814394428d851a02ec03382d1051215842bc829707aa0dc41ec836f0ebe1dc420c8789081e323c163c4710b461c0c1788036851b16dc033420980ce0b4407587c70b6e1e3c13382650e6607343a540f58f8e14043a5406785ea02ec1ee83d507b210642e180670f921ed420780f509b6170c1b0835f07b20f5420c8115001e144c1e4809506160c7a07ac339022a0dcc1b8803704120bbc559855104221ea41a280f50df908261cb80d3822a09d419f800f002613ca033c5c306720f641ea841905ea02ec08a800f0026019c3d987b101a6082413a833f0dea0a3417f870909ae1262146c217094204541b7803701ea0e7c1cb8405011a272a104c7b107aa144c3a1850105fa0262069c2e5072e0c6418587430eee1404069406785ea170c1ec83d50832019c3e382bb0ad61aa432f820906be0d84276811507aa003c28983c9012a0c2c2c4877c8413019c3e382f5057615ac35885cf0b860a3418d82090ade0652104c0bb074a0ce408a8275067e1be408d871d036a0d9c104845680cf170c19c83d907aa106417a80bb022a003c009840f058e0c2401b82ff05e60bf4387877f0e9606e4046857f041a09d413980df05c6019c03b43098b860f741ea835f06c20c2426dc31908f50c2608a83d5001e144c30f83c8858f02ec20785c307b20f5420c8115001e0c6c1af836109b60c2418582c689b70bd405d8c290d52103c18d865f0b86136c276c319072d136e172852b0b12140439d431f8b860e5c18c82128637170c19c83d907aa106417a8115001e004c01b82ff05e60bf418d8275067e0c7c2798700863f0dcc1b88ab30aa2116218dc11506e60dc41778ab30aa2084439f834501ea1bba17ac0bb07aa0dcc1b883d909da170c19c841909b61dac28387650eda103c2b386a90d62197c33e831f006e151439c82f506361d722a2c115001e004c13a833f0de2068c37f84f383721266046827300ee037a0d1c1a309310c7e279831906121bfc18f875c89e70d841af82e50ed604541ea800f0a261ce41e48501012a161c18585730eb9136e2b084da89db15843b784db8b620a5a163c513058d11363ba83770ef10e5e1ee83ca86c71c1c1bb870a864b06543b7431b897e2aca168c54b07e104ee1b8836f191d02ee05d85c1027602ec2e1413b863602ec3c287950f361e7415f800f002600541f8854b0a9e1e5c3b08c290d521acc314869f0a921cf41508773041a1d5412f8325064e0bec389813b05a10c6e05d87850f3a0a1c14487610ee60a861738194817702ec2db81dd017604541ea800f00260f6400a841906260a84143829d054a1d8419f83670de606e42764313822a0f54007831d063616841b082c7812a0f22150c0bb0f421e541ec83d50832077408a8373001e0dc400982a10626127c117859300860d14163807706c60372189c2cd06e60dc41ec82c718f2164a163c335022a0d9c0da848b0e250a861ec851e83bb077408a41f384e2136a05dc1150176077613884f2817707743cf83130f3a14ec19c811503e60cfc379850f0d4e18dc05d820906cd02ee08a83dd001e004c00a81b503721c4c168814301762dec3b9420986e20dbc150844883e71e7c189879d0a761e6c19c82e506c207cc379850f058e1aa439e865f0a0214aa0f9c1dd07aa0f74226847483bb1e7c189879d0f360f641ea84190672158408a83970f32145c3aa8457037608dc396825d03ba03ac0f9805909e6037c06e8b2f0412010a279c4db02290e5e18983d907aa106419c8397046e115a163c00f0026005416383190ec213b607882d0846f045413b83d500d606ec59780dd01be010c11b8512872f132427643138f2a1e8418987a10f2a122c27987128627121c3c942a385461e9a17bc97b073e25f2151c79d06ee1ef20a7c2870a9e14da08ac2f70db2053c2cf814f06260dcc1b8859b0b220a8c36a811505ce1b5c144813b156614dc36686ed0aca151208ac14f0b36168c08a4313829e0f741ea86cb08ee15342d1859f05461b5417d81158626026407581150dce148c01b42a3829e16442cd85a306e60dc4143853705460e5a2ccc54f07e217022cbc20d0ef9151624686dc86531e0c174874e86470ca419187828a87086c0414313802a003c0098673029e0fc418945298d6615aa275c2a3055a0d9a269c54d07e10bde0a7800f002600542db86ed05ee19ca195c3a10a850c4e37682f789161b3424384f30db90b5e16b8710839f0f5428681d10a25053e17b81cf0d9e1bac2dc86e909a6053a17bc1cf0d9e1bac27581cf0a520f741ea86e70656098c368831303a214342a2820d01321b5c17b86cb162611d2275c4eb0dd6141c0e785290d9e1b9c37486d519be)) (q (ReplayFast.packedGroup 6 0x13241ec87c704c60804033836d01ea0264532835f0b85088610b822303d607f4035806706da0b94125822101ea095e49b82788497085c11181eb1a2a077c16183cf042e01ac1ce806706da07c412b825504c2098c061875b0f1a108c19a868c83fb003c0fe4223842e01ac007822309c607f2111c06b09c6088c033836d0e62088439a8501126e08de13c806a84470f5410b85130443205426483d904030b4428c41f382de184a0eec2dd052d068e1d18aae82770f741ea847b034606da086c06707aa0db41b88a4f147a148c528822f0a1a07cc56640d3821a034c3c6406b8276019c035879b03ba14e42a685510aaa1e7c3ce87970ec20aec2b484fd0d5e198425641dd80d61e6c1008199037e077433f420187aa0f6420c41dd8b2201ac3cf83dd07960dcc1b8879d0b8616e418a8ab30ec2109c3b9406b87aa0f64100841900ce0db403581dd08a6108411141dd89de15440df81dd0cfd01ae1ea83d90402106408a806b044606fc1b9810b03bb04541b9837107b216c40ee8b410b260d142e04201887a0f541ec84190442088c22b81bf034606fc100422380ce0db41b780e51261088600989b284030dc41b781dd056619fa078c76b01e21c320f9c3d90b62137c28c41dd8b6216e20dfc3d918f10666033836d12620edc07540fd87ea206c20940d384b61d6a059c66516f1019e05980670b8502ee39885950f81019e05d80b3022a0f5403385b9067203f40dc8b130332143407b8c7b01a5066605d8067022a03f458981b9033209d404681bb822a0f541ec8acb07c5066600784e303a903f61ee80b3079503de08a81b9001e0c6413981d881a704541ea83d91596034a063c11507aa09d428940bb81660f741ea8474816702cc1df8066816702ec2e080b3063a04540dc80fd04aa13ac0cc80f7018e08ba0ccc115016606e407e825501a6019a07ec0b3063a04540dc806701d60774275822f01a502ce05d81150b8207cc2cf80b300ce0454069c3c509d1031e14e80eb04aa0d9a059c1150166031c06680b7036e02ec033836f089610c41ce85910b3e03f401280d306f2066448b86751185034e1b7893b11a20de42f880d283330dbc1bc864f0cd2066409788cd186623520ccc36f110e19d443840fd86e6042c0c982a9054a066406940b38166045407e859f06ca0d0207ec5c1017702ec2b08579029e019c00780fd09c6076a07ec0bb0ac215e40a78d14817702ec2b08579022a03f404680b30682095407581558b3619fa07ec59b01f9035e08a80d701b9051e1b8836f08aa0c440df40fd8b6e02ec033811507ba0f541b98371002a2acc1f8814705520a94075847704aa113c02183c509d206640df40d78446035a05dc56100ce04541ea80bb00de138c288822f042e07ac27a836f005624e44448235098a22ca05dc5610af2053c20e40b3878a019e03385b9016602ec24f80fd0a960dcc1b8800f03fa092a07bc2ad054a08ba05dc0bb016603f403384bb040a170408a83d507b2106402183410846037205dc25501d602cc07e806706e60dc40ff80bb02aa154c24f85370ada06ec2dd857b04420b0c294869f0c3a1a1c10082990f221d3c19480f684030b0c3438299040108863e7878f0e961dfc19182e90ab62b9407b41bb80ce04541ec82208177019c07e81ff04aa03ac05980bb022a0dcc1b883d91a2a1ccc39b8553093e14dc0dd85bb044309c428f41bb8ada1cc412a81150af61ca40dd82710e5e1c94207833083770cb439182550e560afc174864306a10556059800f03d60752086c25d04ce1d4a059c0670b8203f4059850b039a0434033811507aa003c00983d904ea1064021851f068a089c56c410d80ce04342dc40f581ea1f32086c0670b820f541ec835f08320c4a082c12702aa291a07ec3d901fa0f5420c40fd80ce1704059811501fa06ec16784ef04ee0884189836681fb03f406280b3022a0f5400784ef059a09dc1108313020a0d9c11781b916860d0207ec10d01fa0452086c10d027602cc0d1c54d02370dcc1b88cbe821b0454277806b020b0aa41b8836f0b9903f62b182c90189034e06987b7077a1c82069c0d30e32121c38b40d3891612343d540b38b72019e033810507aa0f6420c82650b860ce411b845880cf019c1ea81050a1a158405d837306e20f641b784190b860a2419c825f00860994166823709ca02cc28b85b10a6e14e42aa80d30412115c02c810d02361ecc3d887650eb21c6437a85590ace09fc15d86a70d5e03f434d85250a4e0e7c11d8a0c8237068c3e3876d0e3e1bec28d82b9023617e434c41a38ace1abc358869b0b9e146c37c871d058a046a069c561020a0a241b9837104ca019c2d885370a72170c19c83d907aa106411b80bb086e0a343dd87bd0dee1ebc287840f0d6219f40d1870b0632034a146c28d00ce041421b856105120dcc1b885b10a6e15542e1833907b20f5420c84fd0b1a1dac17282ff01a61c32146c067020a10dc2b0828906e60dc413285b10a6e15542e1833907b20f5420c82370f9a1bf43b7819501e20b94069871084cb019c277425f820a170c0338c510229082610483a1073e266a104c999074a29fa082c2090af2019c2b080bb07aa0dcc1b883d906de106413282b50512134c2c98463054611f4614840f0d6600dc34f82e705f20bec226836305c61304193825f0912) (q (ReplayFast.packedGroup 6 0x49c0c8817d1096023463240a58146103406e80d3195203342a183ef004e0e7c3488639044e1a3c11c80a5086a20ec5bd85ed1522195c3328aef0c6610fc42440d38146103406e83ef004e27ac06989f10a462de433385ff0c72089c34782d5086a052c261812681a7003c45f83ef00722ee42cf8bd7011a0c0c23d40cd8082291404c839f0177148c6628c30816314cc5da40a78b3a084a051c69301460fac05380b11545029e00c80a3016a003c43b83eb081600e405d40a399760064206897903ee010a049c00f005a024c5bf8ca7014e028c08480170b0210b456640b1845602c2047ca910ca6023c2ef40af8ac60a6a047c489189500661e38019011e26d407a80af019a193451e40cd8036290c47888ed0746103402181a513d2026c1f68adb1725023e00c80f5011e1e2c51e408f805a0fbc02c840d008613a404789e8803303d4057803b0746103406685230106034c4de8be5162a09742ee8a910032193406b40d387de033429180f500b21034016878b14a2010c27489f1011f30ac047812702962f12066c0af01ea193406983a3081a033406789bd136e010c65981ed133903de1fa83a310cd034e07b803b0746034a07bc3f50746007c685863b196503d625d8bd681e3342c09c8547048d035e4f8804314a1034e5c7869113d608e461840cf806211ba066c01b003e26da05dc24f07be0fac01784390afa147a057c3c7017626e43268a4d074a007c51f80af147e00c42068a550086148c0e389ec815f193452683a5017626e401884b5015d02ee65483c714aa193452683a5003e103451f80430a4627b465a83f903d61b9468540b982c60b6c69840b785060a142e2409580620aba045c6b7136d01be1958a67074a2612035c5e9047d019e5e98100802b00cc2474013861a3382007c013001e13d404581bf045d004e00783d50b7214340e7800f09ea0054035837306e212dc26e8ab30f861f143b4877b0ae60bcc2a0400f802a01ac033836d001e004c03784e309c21f043a387b909fe24dc125809480df004c00a806b07b201bc26e81fd0f821d1c05b850104021f1205bc06b00ce0db412b406f8026003c0eb401384f6085c00a806b073a019c08a836d06de004c03781db017229ec4ca8cf90076195432c8b850bb617cc58a89d5011a00745be806100be294406680b701e22994504825d107502e60ed806f0026005405c80bb0a46033a05dc0eb042e0054033836d0176034c4c1811504ea17040a785c281a733e42498b14817706fc033811506da0f641b780bb14c102e61b6836f03b601bc009801500ce045405c89d1019e148c0698a60819f01ac00780d681730db403581db00de004c00a839d00ce045400780cf0cca194c67c847f129e257c05c89830a46035e3e084e109ba0762067c06f07ea0db403581db073a019c08a83d9082a148c0cc80cf011a035c07a80f7015a147c12789f481ef0f741ea85b708f503d62e185c109a606da06bc11501a7033405c80d6819f06fc033811506da0f644e080bb84da09d45a081550b8501be033836d042e00540ed899300de089c4e9406f86de019c1b68a7900d60e7458a85dd0ca60fec64f4013822a02ec03583c5044e045400980d901be01bc0da8b70818f00d445d40bb84ea01be14385990b850056264806f017603d4063874d0e9614ec0678067002a01bc06987450936077425340d380ce0db449b8287046d033e06383d50a2601bc1ea80c703a21432063c06f050e153c1f884c907b2146205dc1d10392139a045c06707aa0db41ec8acb080501be03780bb00d604541ea808b0a2602342e180c7019d022e2cf806f81760054264806706da24d449b806f09ce022c069854b0235034e08a808d00d6170c13a80cf837206ea045cd1500df00541b6806706de29ec05d814b01ea01ac1ce811503d6138c0378995003a00ec03085d7170a022c4ea808d0e961d1439c849b0a7a30dc1be40bb802a019c1b680bb126a24dc09d40bb8b3e0e5a00ac4c9002a033c3e380f50e92074407b873103be1dac61486af0c361a9c3618685094212fc0ca80bb021a160c28486950c4a04443c680d305ce165a088c3470b6e09a43e58c410a5a132a086c76b06e60dc43e482f30efa2acc2dc40f789c601aa067c01500d60f6413d819918f209e200ac4c902c204340a384e7086e0454035801307b200540e480cf033231e428c83430b6233dc33f85150aae170c2278273036a0442067c437022a019c1ee836d002a16e42e1833901ee09cc06781b50286116c16b41dd8cba223a0edc3c500d5053e2cd83f0821b04340a3c0f509921f1c3dd87490936139c29e806703921dac1118c28821b01ac26481dd09ce09ec08a806f037e003c1ec85190b6214741a184d30b6e053c0f2826f03fe0434594814703b608340468b4501b107fe08a819b185d07761ea83d903b905862d1816083bb2b2c0cc4161886e0b9426484e70392163419287cc81eb132410b80f503ba0884217809589ce0db40338937042e0f5400781ff0406299410882130676097c2dc80c316f602540b083670b85097e16e8292844303d4264822109cd092e0ed8b59029d088610b800f03b6080c2a782210529088e25586ae83bb0f5428840f58976088c0f582171a2a03d4125822103ba085c183846a8443085c18240f58442085c11181eb03fa) (ReplayFast.packedGroup 6 0x11c040c3c50101018600f803b07460fd464f8c4b099210fc273845503d610c45cf806081cb03944ea413b8086229c455806d129d04de4a689a080af32142188056823310341c381a282231a742ef410f935a116c5e2410d873e0fd42ee85e10ca617643278c9f050233ec65181e903be0b0424d85470951040e15785e10c9e07a425085dd0ca613144e68c9e82030e7c0e9403f873e00fa078c39f07ea04941e28b811909039602189a681af0abc2f085d90bba194c1cf8c7f0b96151c1fa802300620a9a069c39f07ea2de43328a910ca620ec23f823b01e1032667480188177056400c40b5892e0062058c3f50746006c018409396aa0062041c65300820dac241848902fe0d3c0aa838e80e70084018c21d01a500761e3801d073e01cc04183870746260c59b8019046601440ad80c10062081c0b380bb143d020e081801c80e700741ce8073164232a400e8073070e2cdc00c8ad7073e020c50483e1176217ac2ff809319de28ca049c9370325020e1c3823300320e7c1fa808313fa334c08889e28107148c1c380b480e700741c3810301ca043c00e8103070e020c21280730031020e1f7840d15520374470401d87de14bc00e4081824a046200ec38707de00740408093005a02c400c80d704620a2c064808312ad035e00e808101262e3c4ef40b1967e2c6c4ef4093878e007404080b1070e2aa400c810d012502c61e38081003a25a40208387166e22ec00c40938f16287a040c3bb070e2aa400c407583ce27ea00ec78b003a148c1c38aa9003204f411983f5003a148c20a8665152219b457c866715b62aa404080b100ea024c5134075803a148c1fa84150cda2be41c38aa900ea0062058caa9003a0fd429184150cce17fc1c38cef0031024e0128205026d020601684f504aa0fbc206808112da02462748808810308cc291838700320954080808109ea103409d804301ad02062918075998a1a8200ec78b003a2aa41f78081003a01d402c8aa9070e006412a840d0086050a040c02d00b20954206814680eb08cc02c8aa900720954058401d8f1600741c38aa900320eb44b98a3304a214d44f3401d8f162aa400e823300720e1c00c825507de0fd420682270102024c03a804313290206016822701221a3c12a840d01ba0eb45048099040a00941a685b516a6128425f8315078a342c429826310b1007655483870032040433185ea8013007401d80e301020dac61985230cce1104004849d03c2171c34584ca82ab13c41f240b3803e00ec1b58675174e213c1bd8a9109ee02ca058caa5081a0374049c235154a02c4049414f92b6010c4c14127824e11020a3c0dd1011035e09e895c80e700b41138435081a010c11983f5028601cc06b4143932a20cc519413b827a262a09ac3c506a504b601483371aa2003c3014127803e0e8c1fa8cb303be03c208dc531087a323a06bc98b12da044406b40318f16035c489803113e904564198a1e8223125c62c89ff18a9043e2cf818117ae16e42578bff0b62042c5004031878a00c2086c02500820e7c5be81170baa1824648410987de07ca082c39f07ea18cc0ba86670cca044c41e40d78f16260a05ac0190082124204fc55d0abe0e22041c3a30a4101ce291813c801b00344934031804e02d40394019878e020c018840d013e036c4dc8a3f003225ec47b8039078a081401483530602093410a8caf05be05c4320846880cb00cc0d940318032020c4bd840d006204d456b8a4c8063027c04189b9147e00644bd8065149a00c447b803917ae12845ff8d170809003e0078332819f003c08740a5801e34da045c00f07bd005e0078016810719341e38019013e020c05280cf0072103406b88f312f228f40188105073a00a4102808b01b60d4c16c824d041d0416291803107ea008469640d789ea103402180d7043a27a41e08d0f0459035e27a840d0086224444a852313d1033e06b83c7019e0e7c522821f11e60e7401c840d147a00a4102808b01b60d4c126833d042a0b7c0b887e306021fa412d87e68117081401488f3008a013c3138253031e05cc0458126819f0f1c1fa80cf148a28f410f8523067a0c3a067c4f5081a010c067852300a227a410f8894819f008c44880cf01df087c02840d787ea25e44bb839f078e008c10f897501a7148c69640a58106027c00c8949081a2b0c1e3840d136e13d41e4812d078a208204ac239195d020e00c808312f22eec5284083803202941e3840d012a010c52189f10106225204acbbb073e0fd44ba803115d602542c58bdd12b1029604f89bd0032027c5dd89488147044c640409f813e12540528ad7013e02940178c2b024e1ab40a580a3003210344ac897502060fe445c897f0a4619aa052c3ef013e02940138808817701040718bc30b4902961f780a3003225644bd897512f200941cf80a5098e25fa052c39f008202ea04fc3c7014a028c4f48a3f07de103406e80270d22089c3478239086a052c04f8126819b32246468591021611da052c0a3081a03740138cd50146103406e8ad7001e028c20680dd004e00e405288f701de02940518ca914aa27b4093817d0322148c5238543019a041441b40cd82fa023442540a5801e028c20680dd004e00e40698ca9019a150c05288f314a2148c06b80ef86663254007802702ce0ccc6a28aad05be00441a580ee81af)))) (q (q (ReplayFast.packedGroup 6 0x10fc2648113009224dc504802b08162ec422a838b0215012600e800307460fd42ee86530012327c01d85e10bb22c3c0f584c910b5007601080030012047458a801d07ae2d6c504401d8006002408e803f03f6000c0048b15042e008400e8bb9018500fe0018009011e0472010c00900420f1c00180b107ea0e8c1c3887900321334077810280430f1c004803f0782052c04b800300360e8c010801d07ea10341c380d9009221e4049404980122e14024804f15020262027c00900060e8c56d8ca3086200fc1e0846d015100fe1e3803e8093000c1d18063001100fe01f8003001210340278b85055e012400183a30012013c031cadb03d212845c28401055d013e004804f00a20434540404f87ea00241d18667082a175c140826301ad012604c821900e900fe1e380090202000c1d1840d00ea03dc06b826300920a040a585a30bae11e456d8ce480070f1c01080031306013c206803f012e007406c804100120fd41c380f5132a148c031841715c6177454885df02e6124400c80050b4a12244b6882502ca060c58e842b0891018e0d08008809f000c0108009043208744c58d0d132900fe1e380210006257c20580f5132a220c440800907ea0e1c4c1821d0a46013c5d8803f073a093c5718b850cce105c33b8b410216125c22c8b29003100fe001802101ea2654050898280070024031803f078e0e7c010889500ce000c04289888007019c0048895042e008c1cf802107ea0e1c1e180310432096421880990426343c44982d512e6000c00c40678012008c1cf83f516f204e457686650a8e2a44329883b0bbe11fc19781e3048e1afc018806a80c700241cf802107ea00fc1e38023081a018c018814e80c7010c4b240498012311c2f085d903620e7c01d8b0f04c60432010c3c715ae00241c3806d00c60084060891300ed0086024806d00ce00241fa8387043a02ec102802101522b8c01885dd073a2a442ef8173024a003458e40638092019c0148009073e22541028063010b13fc33a81e8809301b40048387010a01244fa80a902be0564233805101720062024c08500da002405680a3073a03e446488c70152057c02489fc815b01b400483870175028e03380a180120fd4039408580da019c27a800907ea10341c3839f0046010c01880c1118601de054815f02b20284028406d8052002400e83f5070e0814036809700820f0403b839d014600840428c130bba05cc54880ad024a003458e867a815b05cc48980c1012e103400c80db14de18f41a980b3143d028e1c3806d00ce002410e808907ea2e143338c59092e00646688077801200842c2808480db0814014801d081a01b41ce839f014603042818913008a03e403b8121025201141028029009e180c3138c8b1055028e1c3804700ce0fd4004821d01122e143338c59070e02d2036c06700120fd41c380a3018202b44fa8913004202145c2806d0cce0322056c009040a1802051c523043a0c3a050c049003100fe01f800880cf0f1c56b8066811f343c05440678052002400e8387040a023c5dd8a65014202b41ce80a30132030c0238a09126e00ac20683870032036c0ae863d026a019c5198c8b0167119c60e40ad814228241c38535026d028e49b80a2814324dc102802b0052002400e838700da013c022801901420e7403b811305c2094c0b9841a814329945d58099018605740508088811f00245dd80ad0782023c05980bf82be0262059c92300120f04015838702b2006405480499a0a081401483c5024a26cc630804906b60a44169408f80122254011839f040a00a404740ad881a2eec021839f040a002403a80ad013208642e440ad91aa028e015820500520cdc3558caf05b22d2c1248626811f034c10c8259013220ec2f58adb04f9018e105800880c3164423a40098c9a03d4004801d07ea0e1c030839f02322754102849700c626843108c17092217b429186571382218c12084c913920e3c0ad843f01463042031c19b00b101860048535078e018c07a801d081a03c4047801d1342018c20680f501e200742918009033604f4030408f8a4603d4004819b003a10341e48083892e209a031c0f50012007420689a701ca275405f887e80c3253c02cc045005206bc00b81071689015e2418481022100261e3801d00ae01641c380190c9a27041cf8009012e0fd42068675008e252c06c8b3d016603f421889ab011e30840b285d507a611e467d80ad022616dc0e2405980ae007407a89c680af0e1c00c800900c2148c02c8b790cca2a442ef839f0ca62bbc21f8097003a0fd4206805701b21224413405980c2148c0048041012e19341c38019003a0fd420688a51152041402c83a318660364618866d0cca19a411c823b047a2be454885d90422177c10b817300c607bc0418826820b0e1c00c864d003a011c4a740618c9a007407a89d5073e00241fa813b12aa04bc00f812706f61284082808f0baa33ec63a811304ba2fa4030413b870e04de02380188013193400e840d028613d400480f18b1e267a004c0f107460fd40a18c330cca194c625843f0cd217643338adb0c9a007409b814309ea103402180f10c9a0e1c00c801d001202ac4d640f1828613d4326838700320074206813b133e26844a2852301e1050e206801d0c9a03d4072406380c62d3c13540478052081409283c500ee) (q (ReplayFast.packedGroup 6 0x148c1fb801f0042009404d886900d5009600183f712a226bc1d280628043148c1c181650fde01ac012800312a20e94079401f8682148c10e880b00ce0fdc011821d010e17742918359000626340ab896f02ca03c200bc2390261004e09280290d76005c034808e801b04941c180c501ae0032007c043001e283c0098a57003e008451c8233198a00dc0a88c6a8043334c00fc043141e295c0bc83ff13b60f242ba8a39004200dc10c80a1133600a400f4021941e295c1a48c190139007e011817907fe08641a683ab02ba021c27d80330bc629fc30781a902262e5a009c00f1552010c50789db0046004c51c801f04320264657815301c6069a00fc17d07fe021c2ee8a9102ae027404a80988027276c0218a0f07fe004c4cd8341006a007c0b980a10756085c6268098803f266c0b284670306250c45081c1037a0d845838113006e086406a839d03860822009c16508ce060c4ed8043141e0ffc4a188a1002605cc0c3834b003e343c04c401f80520eac020808514fd004e0b2801301320d845634013963a038401480230432057c54085e10cf208140738405124a03ea007c0430042003c274801312c627bc00f811719a6064403e89e50fa6053405a816f0fc1007e02189a512c627bc43c8a0b075e23444678b8b080e13440fc820318da2392009c021001e13a46608021001e010c27483690026064403e8801003e087427c8953028226c200fc369014e01fc3fa857512a6007c01a8cf1044a213c2f585ef006e13dc56d860f069a1ffc1bd83f3039a016c3f940138042010c0098217043600dc2b882db1aa2168c0b48b0d01d20c8419a8196802700840078043012613a4009829f016e168c0b4838d016202bc3ea87e5022e05644a940af82f202bc3ef87d109fa05643ed8953039a211c5c589d6816302cc05840b780860a7c2748093006e2db41a68805015e0e343eb4013812605e43fa80af0fa6200c05a82e502d211b40ca8d4300261fda05ac03705560d343fc40af822e254c27d8067132d024e4be89bb003e087404385dd15222f3411c81f9016e024a053c9b1014225c203fc97d014226ea007c021001d01b61e28205096613ba024c3ff08c20544024400f801e0f141028d09093e12cc0c98207101e01b4015c205078a08cc1f78029044e029c5a98123011d003e1e480bb079200a402183c5040a21f408d849f0c7a0484015800f02e232542fd80b5029100ae10288630b4616e428b8cae801f00a401582cb0c8e07542338029001e325455681450c7a0b7c10680af069500ae0c8807d030a1f82010c0e50042133401b821b1552010c4b188cf134a00ac0358a0a80570fec01540219552008202ec0cd00af12cc35c402181ca0d0402e8953116222d4459806b13ae015c0b2802080af007c1ff807f03360da41d08b5515b60dec25184a501de13dc318845f08ba015c2e988290d4e067a077c827076a20b202ec4cd006e086c1ff8023010e17742f08a9102ae176407780a1006a00ac5e6817300ba0594474806b146901760de811300ba0974078c15f0fdd03be445888912e205942338183112e2ec447280cd042a0f4c16f8ab881cb08140148085008d035e0fa816508ce060c1a58b07030e2b1a05cc97f079a006204dc3a5051d023e22c808f08ad01ae268840717620ebc05c8b8b0136070c2728203097e01aa036c3af1716080c348824d00d9023e214808e81a700a405e86a2819f264c5038cf1149d002e1d4800a819726f44aa8cf1134d002e1f3800a8193087458a863f011102c64a9821d016101ae1c08537019201aa01dc03b077211642288113087e0174421838e809b2fdc1278677009a20ac418821481932c1c2d985c081830ec42d180bf8b860d741aa806c81770ecc44640b9875e047c223845680cf13441d7853f1715018608483db075e0e041ca8cb70886135426785930b860d541ae806680170dfc21d8c07096212f40308385001614da05bc3fd005502d616f83528167045c3ee408b880e001404540b181b202b6112880a8153036c41340a380062982050c0cb1629027e0378a628137110c1c9409788162262030c46500c1024e00c8a52811f033c224408580960ec455a407d803a188c4f74077803a27ac0bb89e280cf012c03383b100d501b620381c3070201ae60f85d10561019e2b28d2880c7179c5d3405f92be25b40ab898a809f33bc518404998aa183430585ff15222a1a01fc66f0c2219940bc84970a0a06b4513834d143d00ae1d081028043052c0b58953178a26c200ec17909b1000e32680028013087c10e8050800700241fa838700060e8c00d801d016200fc08e8b150042087c0158413033a00641e38228807f0024001801d0162006c01d83a300fa0fd41b585dd0bc22e1432985d90cce312c64f8b0f00be104c16081df03e2185c34284cb09e21112010c009003a000c58a821f023a0084024803f16b627f2024c21f0162023c028401d8012000c00d83a307ea0e1c00e804f023a00ac0248413033a006426680be809f002400d803b074601f41fa836b0bba17845c28a910ca602dc2ec86671076027c587841504ba026a024c009000604741eb8b148057002458a801b00760e8c03e83f506d619943348a910ca602dc2ec809f0c59007601080090006006c01d83a307ea00742ee85e10ca617646258c9f00be) (ReplayFast.packedGroup 6 0xc5308cf3138200240018a6101b2005a007cad7001a000c18b8a60801b298c56b8987001a299c075800a801b27140048b150bc217642ee865300360fec21d803a800b0004021800507920034001800f136a267c4e1849702f212e405d894a801f0024001800f003e28fc4fb8c770721003e0048003017628fc4fb80650721003602183c9138a27e4520800902f213ec1c880a114ce00cc4c383b30315001600080050086000c006899f13860c5c1e6894a801b000c1fb804306d2014400482af0bba1784548864f001a0d04008814b02ca003c009895b13be0d6461c84f70731004e0098969074a2cf415b83e9075e06244114011868200241578b850046000c0218011003f002400bc3af00ce16fa00ac3a516a900464c2806f16aa27da006c00300a2003418b800f93ee004c510400d82ca119c0c1831701010016021800113f20ffc4e280090046246c1ba805101d60abc00985dd170a288c548816508ce060c0028987068202845e68b5502e608e404f81c100aa2c1a002c051008627e44e280131446246c075800f008d00063268001001a29f40088015000a29446a38a3319aa009c4198994802b1934000800d002229f404c8aa914a2125c00a8a3318aa198c306401594fa000c53d85f7002329f44ea800314f6004400a8a51003e28cc0038016803f294424b8a5113aa000c53d8b0d02e615dc08b8017987a265200ac4cd002329f44ea800314f60264061801114a2125c1a6815d0112178c5c2860f0cce34e46748179073a05ec504401194fa000c0168a7a801b0054006864d000200445c78016803b119c1f78409090a064a00bc0dd002e293c06785eb19a617fc02740178a46334c00f400587de00140b640159552004600680010c9a0044291801501be005c04189b6802f1934000800d0022005429180df0082148c061801d0042000c4db89c913a232b41a6801718690086291802101122e143338cad174a0062010c5231016000c0108c350472083440b8ae30bca2e1457c866704d232b41758a44804300640ae8a6c803b148c00e89b7129e018c4d0401d95c600a42ee8497152200644bc89eb08220fa200ac4cd003a2a8400a401d81560056266800d01b2000432680110186005400e894f021e268200ec523000600941fb80c908b617942ee87ef15f22a4402f8407011611cc4178b4d16f6085440b82390d4a09a417689fc802b036429181650fde0e0c001801500d6274200ac00302be01ac5364011801a1934000801501be004402680111326293c4e9803702ba0d3410e8b150bc6183c08b81a902e603fa00ac01107a202ac008c99313a6087458a85dd152224c44998a0701b2033c1ff80d1174e2f340b98a310472001458e8165030600440e088ad160d003600683ef027e00341198b3707de005429180010c9a00740c88077004232b43fd866f0c22125c01f869713f90086522821b044e212a00eccd3001b00541fb80010c9a0034010804518b2199c2ff801d007201244d68cef136d01261fb8c590cce2e1410e818d011100e60018049007204b2024c39b125d007629180db003a007a014c21d0051011601c849701820062010c4cd001b003402c800d0c9a0004061801507ee036c0108c590cde184401489a1139226dc0bc8d5880530fdc0d08c58801b19340008015000600340528045017a034c038892f012d009601289d0801b0034001802913a2012c35d83b101da01ea014c003062e00965028a6d002628ba006c00307ee00341c188ab13a2003e1d8800e801b009435d83b1001900961c1892f001e0e74039401f832201dc400401d804a2c3200ac64d000200545038bf900b10056326800101ca005461e8a78802b293c0bc89330bbe17ac5c285ff002a2ec40c9804e802b293c57a89d28027055c2ee8c6e801f049400680d7002601e2000c043001e007c00a800112ca0e9400e89f119d2199454880290196334c41989e680530e9420f401d801e007c0008043000600b450640018086007c00a800f005213a40008cd3003a0124001897f133225cc24b805d0775000600a802909d2003c021801f000601244bf899912aa125c0bc805d02f20fdc6748159000101762688407073a31b464a87fc80930e9401a88bb017100a6554800f003e00541a08003005200b6450806a80530fdc104899913b200d40978ca30862224c04c8219075603541228173022610cc51b4015803e003c0218015000630f45064015803e228400780e5002a0fbc102806d078a127c0668c3d0006006424b802c802b0814007801f01ca00a400183c9026600644ec8015036500b60bc816f02ce02640248a36804b325c2b8401f803e0fbc012802d1552024202dc3af00b900c615680c5067e072a012c031001e007c59b80390a46010c0128497040a08cc59b83ef00da0f14413849f032603340c8808d10a2217c0bb821b13c100c6021800f003e2cdc1f78523004a125c0bc88510a5e0642012cb37187a006200fc00f003e0f24012803100b5018e01a849080b7010c1e485230152125c00c809b129100c629183f7043a008c15e803106b2202c24b806705ed010610e80ac804b003c021801f0792148c0548021892e02ec00c401f803e003c02180e50682000c2918021128a026c4d140218006148c1fb821d06b221bc0358960803f13340728341001e))) (q (ReplayFast.packedGroup 4 0x2c004800d092e010c00980dd075e207c1d2895b02f2101c4c787fd10ae0642009c001000a001c61e8008802301841f783b102ce2cd4018805a801b28f402189e9187a0f344ba400b8012298c02189f91482246c61e898719e217ac2f685ff0bb218d4677839d1446015c0c940098016002400580eb0032125c0018a6113ee05e425c898507de245c03680cd032600aa005ca63008627e45338a4102f2177c2f585ff07de33bc2978a228013010c05140079552001600080eb001a002400289b5000e252c00889c10006002c4e1401180860e94063899e800f000c61e89c2800b0024006800500020044003400f82f212e2003c0070b4603ac1d780be800f000c06f8019130a125c003800e8023002400680050002004c02180108027036c05d800301b600644fb8ad7092e000c5308575001f28840b481590fd900360028001138a0024520800d130e168c0078a6307ce2bd42ee8a8d19de2c24511400f9482010c4fc8035091d00364e2800f001a290402189f90aea288c0b485a308da10c40ac85fd0fde13f43f8400f8792003656b8a6280131334002c001000a003400780110006005c00982430012000c1fb89850032006c24b8cff15d1005e00180df1382007c530401195ae000c61e8a60801f003c006864d0021004e12189c28023) (q (ReplayFast.packedGroup 3 0x1d4005898914ca24744908003007a2892001c003002229a2004ca6b001200bc0018c0714d100265358075166e262426680510012330c5124009800617dc53440078002001453580071486000c53480091312090c005ca6b092e01d40078a64801329ac56b8a650792000c05d8a68800f00140008a6b000629a41218a6b138e0fdc03a8a65000e26241a084cd001206ac512400980a2271c0118165002a2e14540400780060c5c5344005800a1e2c0008005000e002c004800d002630f44c18017022a244c00e40179306125c4fa80dd02f200d43fe88bb03220a7c1ce8117080e059c029812b0fb1004e0008005000e) (ReplayFast.packedGroup 0 0x32683a7078e03d40008005000e29ac0048a4301d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21971 : (runProg 6 (evenMask 217) (s21971,get4 s21971 0) p21971).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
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
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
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
  intro h8 h10 h18 h38 h46 h47 h74 h82 h85 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u111 := (R u47 Z2382 47)
  have u112 := (R u128 (R u110 (R u108 Z2473 108) 110) 128)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s21971 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4780 u8 8) u120 120),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1029 82),Z7120,(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u101 Z1985 101),Z3445⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5990,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R u57 (R u27 Z1267 27) 57),(R u47 Z2383 47),Z3776⟩,⟨⟨(R u91 Z544 91),Z6337,(R u91 Z544 91),(R u91 Z544 91)⟩,Z1521,Z2768,Z4144⟩,⟨⟨Z745,Z6818,Z745,Z745⟩,Z1760,(R u121 Z3150 121),Z4508⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R Z4864 u8 8) u120 120),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z7334,(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,(R (R Z2062 u112 112) u120 120),Z3546⟩,⟨⟨Z331,Z6055,Z331,Z331⟩,(R u91 Z1381 91),Z2541,Z3835⟩,⟨⟨(R u108 Z600 108),Z6483,(R u108 Z600 108),(R u108 Z600 108)⟩,Z1550,(R u119 (R Z2858 u117 117) 119),Z4252⟩,⟨⟨Z787,Z6891,Z787,Z787⟩,Z1822,(R u128 Z3199 128),Z4588⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5131 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1177 85),Z7426,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R Z2194 u44 44),Z3613⟩,⟨⟨Z386,Z6122,Z386,Z386⟩,(R u27 Z1402 27),(R u116 (R u82 Z2583 82) 116),Z3880⟩,⟨⟨(R Z665 u69 69),Z6618,(R Z665 u69 69),(R Z665 u69 69)⟩,(R u91 Z1596 91),(R u57 Z2950 57),Z4340⟩,⟨⟨(R Z827 u112 112),Z6972,(R Z827 u112 112),(R Z827 u112 112)⟩,(R u108 Z1862 108),(R u128 (R (R (R Z3315 u112 112) u120 120) u124 124) 128),(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5591 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1212,Z7643,Z1212,Z1212⟩,(R u47 (R u37 Z2291 37) 47),Z3666⟩,⟨⟨Z406,Z6254,Z406,Z406⟩,(R u85 Z1493 85),(R u116 Z2683 116),(R Z4028 u8 8)⟩,⟨⟨Z699,Z6739,Z699,Z699⟩,(R u128 Z1648 128),(R u121 (R u91 Z3038 91) 121),Z4432⟩,⟨⟨(R u27 Z951 27),Z7057,(R u27 Z951 27),(R u27 Z951 27)⟩,(R u101 Z1932 101),Z3375,(R Z4751 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4806 u8 8) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 Z1034 116),Z7134,(R u116 Z1034 116),(R u116 Z1034 116)⟩,(R u101 Z1997 101),Z3464⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5998,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,(R u121 (R u91 Z1293 91) 121),(R u47 Z2389 47),Z3789⟩,⟨⟨(R u91 Z554 91),Z6449,(R u91 Z554 91),(R u91 Z554 91)⟩,Z1528,(R Z2779 u38 38),(R Z4164 u112 112)⟩,⟨⟨Z755,Z6826,Z755,Z755⟩,Z1786,(R (R Z3181 u46 46) u64 64),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u85 (R u82 Z1128 82) 85),Z7344,(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,(R u121 Z2093 121),Z3564⟩,⟨⟨Z343,Z6063,Z343,Z343⟩,(R u91 Z1385 91),(R (R Z2563 u18 18) u52 52),Z3859⟩,⟨⟨(R u108 Z611 108),Z6503,(R u108 Z611 108),(R u108 Z611 108)⟩,(R u27 Z1560 27),(R (R (R Z2884 u52 52) u55 55) u64 64),Z4268⟩,⟨⟨(R Z798 u8 8),Z6917,(R Z798 u8 8),(R Z798 u8 8)⟩,(R u116 Z1847 116),(R u110 Z3203 110),Z4616⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5214,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z7436,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,(R Z2222 u111 111),Z3620⟩,⟨⟨Z391,Z6132,Z391,Z391⟩,(R u91 Z1422 91),Z2594,Z3886⟩,⟨⟨(R Z670 u69 69),Z6716,(R Z670 u69 69),(R Z670 u69 69)⟩,Z1608,(R u57 Z2955 57),(R Z4356 u120 120)⟩,⟨⟨(R u82 Z920 82),Z6982,(R u82 Z920 82),(R u82 Z920 82)⟩,(R u37 Z1879 37),Z3321,(R Z4716 u120 120)⟩⟩,⟨⟨⟨Z174,Z5954,Z174,Z174⟩,⟨(R Z1225 u8 8),Z7657,(R Z1225 u8 8),(R Z1225 u8 8)⟩,(R u101 Z2320 101),Z3691⟩,⟨⟨(R u65 Z443 65),Z6262,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1502,(R (R u116 Z2696 116) u120 120),(R (R Z4040 u8 8) u124 124)⟩,⟨⟨(R u110 Z707 110),Z6767,(R u110 Z707 110),(R u110 Z707 110)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z3076 u44 44) u52 52),Z4452⟩,⟨⟨(R Z985 u81 81),Z7070,(R Z985 u81 81),(R Z985 u81 81)⟩,(R u101 Z1937 101),Z3382,(R Z4757 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4831 u8 8) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z7295,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,(R Z2032 u38 38),Z3475⟩,⟨⟨(R Z296 u69 69),Z6030,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u82 Z1344 82),(R u47 Z2406 47),Z3814⟩,⟨⟨Z560,Z6454,Z560,Z560⟩,Z1536,(R (R Z2802 u117 117) u120 120),Z4184⟩,⟨⟨(R Z772 u111 111),Z6836,(R Z772 u111 111),(R Z772 u111 111)⟩,Z1799,(R u128 (R u110 Z3187 110) 128),Z4552⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5063,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z1133 82),Z7354,(R u82 Z1133 82),(R u82 Z1133 82)⟩,Z2117,Z3575⟩,⟨⟨(R Z350 u69 69),Z6069,(R Z350 u69 69),(R Z350 u69 69)⟩,(R u91 Z1393 91),(R u116 Z2570 116),Z3863⟩,⟨⟨Z639,Z6538,Z639,Z639⟩,(R u27 Z1571 27),(R u121 Z2933 121),(R Z4300 u120 120)⟩,⟨⟨Z805,Z6924,Z805,Z805⟩,(R u108 Z1853 108),(R u128 (R u119 Z3239 119) 128),(R (R Z4660 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5294 u112 112) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 Z1193 119),Z7450,(R u119 Z1193 119),(R u119 Z1193 119)⟩,(R (R (R u108 Z2270 108) u112 112) u124 124),Z3641⟩,⟨⟨Z396,Z6140,Z396,Z396⟩,(R u91 Z1428 91),(R u119 (R u116 Z2626 116) 119),(R Z3992 u8 8)⟩,⟨⟨Z674,Z6722,Z674,Z674⟩,(R Z1628 u64 64),(R u121 Z2980 121),Z4372⟩,⟨⟨(R u82 Z927 82),Z6992,(R u82 Z927 82),(R u82 Z927 82)⟩,(R (R u37 Z1888 37) u38 38),Z3339,(R Z4733 u8 8)⟩⟩,⟨⟨⟨Z188,Z5960,Z188,Z188⟩,⟨Z1235,Z7694,Z1235,Z1235⟩,(R u110 Z2374 110),Z3719⟩,⟨⟨(R u10 Z471 10),Z6303,(R u10 Z471 10),(R u10 Z471 10)⟩,Z1506,(R u37 Z2706 37),Z4072⟩,⟨⟨(R Z718 u74 74),Z6771,(R Z718 u74 74),(R Z718 u74 74)⟩,(R u101 (R u65 Z1703 65) 101),(R u57 Z3111 57),Z4472⟩,⟨⟨(R (R Z1011 u18 18) u52 52),Z7079,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,(R u101 Z1941 101),Z3388,(R Z4766 u8 8)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4852 u8 8) u112 112),Z35,Z35⟩,⟨Z1109,Z7299,Z1109,Z1109⟩,(R (R Z2058 u112 112) u120 120),Z3509⟩,⟨⟨(R Z322 u8 8),Z6043,(R Z322 u8 8),(R Z322 u8 8)⟩,(R u27 Z1371 27),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3828⟩,⟨⟨(R u10 Z577 10),Z6462,(R u10 Z577 10),(R u10 Z577 10)⟩,Z1540,(R (R u119 (R Z2853 u117 117) 119) u120 120),(R Z4228 u112 112)⟩,⟨⟨(R Z776 u111 111),Z6853,(R Z776 u111 111),(R Z776 u111 111)⟩,Z1815,(R u128 Z3195 128),Z4572⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5086,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z7374,Z1148,Z1148⟩,(R u108 Z2145 108),Z3598⟩,⟨⟨Z382,Z6090,Z382,Z382⟩,(R u27 Z1397 27),(R u116 Z2579 116),Z3874⟩,⟨⟨Z644,Z6570,Z644,Z644⟩,(R u91 Z1586 91),Z2946,Z4320⟩,⟨⟨Z817,Z6937,Z817,Z817⟩,(R u116 (R u108 Z1858 108) 116),(R u128 (R (R (R Z3311 u112 112) u120 120) u124 124) 128),Z4676⟩⟩,⟨⟨⟨Z141,Z5454,Z141,Z141⟩,⟨Z1205,Z7633,Z1205,Z1205⟩,(R (R (R u108 Z2275 108) u112 112) u124 124),Z3651⟩,⟨⟨Z402,Z6236,Z402,Z402⟩,(R u85 Z1475 85),(R u119 Z2633 119),(R Z4008 u8 8)⟩,⟨⟨(R u10 Z682 10),Z6733,(R u10 Z682 10),(R u10 Z682 10)⟩,(R u128 Z1642 128),(R u57 (R u27 Z3003 27) 57),(R Z4396 u112 112)⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z7006,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,(R u101 Z1894 101),Z3353,(R (R Z4744 u8 8) u112 112)⟩⟩,⟨⟨⟨Z192,Z5981,Z192,Z192⟩,⟨(R Z1249 u120 120),Z7733,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R (R u110 Z2378 110) u112 112),Z3760⟩,⟨⟨(R u10 Z481 10),Z6317,(R u10 Z481 10),(R u10 Z481 10)⟩,Z1511,Z2757,(R Z4108 u120 120)⟩,⟨⟨(R u47 Z733 47),Z6783,(R u47 Z733 47),(R u47 Z733 47)⟩,(R Z1734 u38 38),(R u121 Z3132 121),Z4492⟩,⟨⟨Z1021,Z7110,Z1021,Z1021⟩,(R u37 Z1962 37),Z3434,(R Z4773 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4781 u8 8) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u82 Z1030 82) 116),Z7125,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,(R u119 (R u101 Z1987 101) 119),Z3446⟩,⟨⟨Z247,Z5992,Z247,Z247⟩,(R u57 (R u27 Z1269 27) 57),(R u47 Z2386 47),Z3780⟩,⟨⟨(R u91 Z546 91),Z6338,(R u91 Z546 91),(R u91 Z546 91)⟩,Z1524,Z2771,Z4148⟩,⟨⟨Z751,Z6819,Z751,Z751⟩,Z1761,Z3158,Z4512⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4865 u8 8) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 Z1124 85),Z7335,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R (R Z2063 u112 112) u120 120),Z3550⟩,⟨⟨Z332,Z6056,Z332,Z332⟩,(R u91 Z1382 91),Z2547,Z3841⟩,⟨⟨Z608,Z6484,Z608,Z608⟩,(R u27 Z1554 27),Z2875,Z4256⟩,⟨⟨Z790,Z6892,Z790,Z790⟩,Z1825,(R u128 (R u110 Z3200 110) 128),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5141 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z7431,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,(R u108 Z2198 108),Z3614⟩,⟨⟨Z387,Z6124,Z387,Z387⟩,(R u27 Z1403 27),Z2584,Z3881⟩,⟨⟨(R Z666 u69 69),Z6620,(R Z666 u69 69),(R Z666 u69 69)⟩,(R u91 Z1597 91),(R u57 Z2951 57),(R Z4344 u112 112)⟩,⟨⟨(R Z828 u112 112),Z6973,(R Z828 u112 112),(R Z828 u112 112)⟩,(R u116 Z1863 116),(R u128 (R (R (R Z3316 u112 112) u120 120) u124 124) 128),(R Z4700 u124 124)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z5601 u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1214,Z7644,Z1214,Z1214⟩,(R u110 (R u101 Z2307 101) 110),Z3670⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z6256,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,Z1496,(R u116 Z2689 116),(R Z4032 u8 8)⟩,⟨⟨Z700,Z6740,Z700,Z700⟩,(R u128 Z1651 128),(R u121 (R u91 Z3040 91) 121),Z4436⟩,⟨⟨(R u27 Z954 27),Z7058,(R u27 Z954 27),(R u27 Z954 27)⟩,(R u110 (R u101 Z1933 101) 110),Z3376,(R Z4752 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4809 u8 8) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u116 Z1035 116),Z7137,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u119 (R u101 Z2000 101) 119),Z3469⟩,⟨⟨(R Z272 u38 38),Z6000,(R Z272 u38 38),(R Z272 u38 38)⟩,(R u121 (R u91 Z1296 91) 121),(R u47 Z2392 47),Z3792⟩,⟨⟨(R u91 Z555 91),Z6450,(R u91 Z555 91),(R u91 Z555 91)⟩,Z1529,Z2797,Z4168⟩,⟨⟨Z758,Z6829,Z758,Z758⟩,Z1787,(R (R Z3182 u46 46) u64 64),Z4532⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4887 u8 8) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1129 85),Z7345,(R u85 Z1129 85),(R u85 Z1129 85)⟩,(R u121 Z2106 121),Z3568⟩,⟨⟨(R Z347 u69 69),Z6064,(R Z347 u69 69),(R Z347 u69 69)⟩,(R u91 Z1388 91),(R (R Z2565 u18 18) u52 52),Z3860⟩,⟨⟨(R Z612 u74 74),Z6504,(R Z612 u74 74),(R Z612 u74 74)⟩,(R u27 Z1565 27),(R u57 Z2915 57),Z4272⟩,⟨⟨(R Z799 u8 8),Z6920,(R Z799 u8 8),(R Z799 u8 8)⟩,(R u108 Z1849 108),(R u110 Z3204 110),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5218 u120 120),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u85 Z1188 85),Z7441,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R u108 Z2251 108),Z3632⟩,⟨⟨Z392,Z6134,Z392,Z392⟩,(R u91 Z1423 91),(R (R Z2616 u52 52) u55 55),(R Z3980 u8 8)⟩,⟨⟨Z671,Z6719,Z671,Z671⟩,Z1614,(R u121 Z2977 121),(R Z4360 u124 124)⟩,⟨⟨(R u82 Z921 82),Z6983,(R u82 Z921 82),(R u82 Z921 82)⟩,(R u37 Z1880 37),Z3322,(R Z4720 u120 120)⟩⟩,⟨⟨⟨Z184,Z5955,Z184,Z184⟩,⟨(R Z1227 u8 8),Z7664,(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u110 Z2361 110),Z3692⟩,⟨⟨(R u65 Z450 65),Z6264,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1503,(R (R u116 Z2697 116) u124 124),(R Z4044 u8 8)⟩,⟨⟨(R u110 Z712 110),Z6768,(R u110 Z712 110),(R u110 Z712 110)⟩,(R u37 (R u1 Z1672 1) 37),(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z4456 u120 120)⟩,⟨⟨Z989,Z7072,Z989,Z989⟩,(R u101 Z1938 101),Z3384,(R Z4758 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4838 u8 8),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z7296,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,(R (R Z2033 u8 8) u38 38),Z3483⟩,⟨⟨(R Z297 u69 69),Z6038,(R Z297 u69 69),(R Z297 u69 69)⟩,(R u82 Z1351 82),(R u47 Z2407 47),Z3816⟩,⟨⟨Z565,Z6456,Z565,Z565⟩,Z1537,(R (R Z2803 u117 117) u120 120),Z4216⟩,⟨⟨(R Z773 u111 111),Z6840,(R Z773 u111 111),(R Z773 u111 111)⟩,Z1812,(R u128 Z3188 128),Z4560⟩⟩,⟨⟨⟨Z88,Z5065,Z88,Z88⟩,⟨(R u82 Z1138 82),Z7359,(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R u10 Z2126 10),Z3577⟩,⟨⟨(R Z352 u69 69),Z6070,(R Z352 u69 69),(R Z352 u69 69)⟩,Z1394,(R u116 (R u82 Z2571 82) 116),Z3864⟩,⟨⟨Z640,Z6540,Z640,Z640⟩,(R u91 Z1580 91),(R u121 Z2935 121),(R Z4304 u124 124)⟩,⟨⟨Z808,Z6929,Z808,Z808⟩,(R u116 Z1854 116),(R u128 Z3241 128),(R (R Z4664 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5363,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u119 Z1194 119),Z7453,(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R (R u108 Z2271 108) u112 112),Z3642⟩,⟨⟨Z397,Z6158,Z397,Z397⟩,(R Z1446 u124 124),(R u119 (R u116 Z2627 116) 119),(R Z3996 u8 8)⟩,⟨⟨(R u10 Z676 10),Z6723,(R u10 Z676 10),(R u10 Z676 10)⟩,(R Z1631 u64 64),(R u121 Z2981 121),Z4380⟩,⟨⟨(R u82 Z928 82),Z6993,(R u82 Z928 82),(R u82 Z928 82)⟩,(R u101 Z1889 101),Z3341,(R Z4734 u8 8)⟩⟩,⟨⟨⟨Z189,Z5966,Z189,Z189⟩,⟨Z1238,Z7697,Z1238,Z1238⟩,(R u110 Z2375 110),Z3750⟩,⟨⟨(R u10 Z472 10),Z6312,(R u10 Z472 10),(R u10 Z472 10)⟩,Z1507,(R u37 Z2708 37),Z4084⟩,⟨⟨Z724,Z6776,Z724,Z724⟩,(R u101 (R u65 Z1704 65) 101),(R u57 Z3112 57),Z4476⟩,⟨⟨(R Z1014 u52 52),Z7107,(R Z1014 u52 52),(R Z1014 u52 52)⟩,Z1958,Z3390,(R Z4768 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4856 u8 8) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,Z7304,Z1110,Z1110⟩,(R Z2059 u112 112),Z3512⟩,⟨⟨(R Z323 u8 8),Z6044,(R Z323 u8 8),(R Z323 u8 8)⟩,(R u27 Z1377 27),(R u57 Z2490 57),Z3829⟩,⟨⟨(R Z590 u44 44),Z6464,(R Z590 u44 44),(R Z590 u44 44)⟩,Z1541,(R (R u119 (R Z2854 u117 117) 119) u120 120),Z4232⟩,⟨⟨Z777,Z6860,Z777,Z777⟩,Z1817,(R u128 (R u110 Z3196 110) 128),(R Z4576 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5098 u120 120),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,Z7423,Z1154,Z1154⟩,(R u110 (R u108 Z2154 108) 110),Z3599⟩,⟨⟨Z383,Z6092,Z383,Z383⟩,(R u27 Z1398 27),(R u116 (R u82 Z2580 82) 116),Z3875⟩,⟨⟨Z647,Z6572,Z647,Z647⟩,(R u91 Z1590 91),(R u57 Z2947 57),Z4324⟩,⟨⟨Z820,Z6938,Z820,Z820⟩,(R u108 Z1859 108),(R u128 (R (R Z3312 u120 120) u124 124) 128),(R Z4680 u120 120)⟩⟩,⟨⟨⟨Z161,(R Z5457 u112 112),Z161,Z161⟩,⟨Z1206,Z7634,Z1206,Z1206⟩,Z2276,Z3661⟩,⟨⟨Z403,Z6246,Z403,Z403⟩,(R u85 Z1481 85),(R u119 Z2639 119),(R Z4012 u8 8)⟩,⟨⟨(R u10 Z683 10),Z6736,(R u10 Z683 10),(R u10 Z683 10)⟩,Z1644,(R u57 (R u27 Z3012 27) 57),(R Z4408 u120 120)⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z7013,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,(R u101 Z1895 101),Z3359,(R Z4745 u8 8)⟩⟩,⟨⟨⟨Z193,Z5982,Z193,Z193⟩,⟨(R Z1250 u120 120),Z7738,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R (R u110 Z2379 110) u112 112),Z3761⟩,⟨⟨(R u10 Z484 10),Z6318,(R u10 Z484 10),(R u10 Z484 10)⟩,Z1512,Z2758,(R Z4112 u124 124)⟩,⟨⟨(R u47 Z734 47),Z6784,(R u47 Z734 47),(R u47 Z734 47)⟩,(R Z1735 u38 38),(R u121 Z3138 121),Z4496⟩,⟨⟨(R u116 Z1025 116),Z7115,(R u116 Z1025 116),(R u116 Z1025 116)⟩,(R u47 (R u37 Z1969 37) 47),Z3437,(R Z4774 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4802 u8 8),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u116 (R u82 Z1031 82) 116),Z7128,(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,(R u101 Z1988 101),Z3447⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5994,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,(R u57 (R u27 Z1270 27) 57),(R u47 Z2387 47),Z3784⟩,⟨⟨(R u91 Z548 91),Z6339,(R u91 Z548 91),(R u91 Z548 91)⟩,Z1525,(R Z2776 u38 38),Z4152⟩,⟨⟨Z752,Z6820,Z752,Z752⟩,Z1763,Z3167,Z4516⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z4879 u8 8) u120 120),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u85 (R u82 Z1126 82) 85),Z7340,(R u85 (R u82 Z1126 82) 85),(R u85 (R u82 Z1126 82) 85)⟩,(R u57 Z2067 57),Z3551⟩,⟨⟨Z334,Z6061,Z334,Z334⟩,(R u91 Z1383 91),Z2558,Z3854⟩,⟨⟨(R u108 Z609 108),Z6501,(R u108 Z609 108),(R u108 Z609 108)⟩,(R u27 Z1558 27),(R (R (R Z2880 u52 52) u55 55) u64 64),Z4260⟩,⟨⟨Z793,Z6893,Z793,Z793⟩,Z1831,(R u110 Z3201 110),(R Z4608 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5146,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u119 Z1181 119),Z7434,(R u119 Z1181 119),(R u119 Z1181 119)⟩,(R u108 Z2200 108),Z3616⟩,⟨⟨Z388,Z6126,Z388,Z388⟩,(R u27 Z1404 27),(R u82 Z2585 82),Z3883⟩,⟨⟨(R Z668 u69 69),Z6713,(R Z668 u69 69),(R Z668 u69 69)⟩,(R u91 Z1598 91),(R u57 Z2953 57),Z4348⟩,⟨⟨(R Z829 u112 112),Z6974,(R Z829 u112 112),(R Z829 u112 112)⟩,(R u116 (R u108 Z1864 108) 116),Z3317,Z4704⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5656 u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1216,Z7649,Z1216,Z1216⟩,(R u110 (R u101 Z2310 101) 110),Z3689⟩,⟨⟨(R u1 Z417 1),Z6258,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1500,(R (R (R u116 Z2694 116) u120 120) u124 124),(R (R Z4033 u8 8) u120 120)⟩,⟨⟨(R u110 Z701 110),Z6745,(R u110 Z701 110),(R u110 Z701 110)⟩,(R u128 Z1652 128),(R u121 (R u91 Z3041 91) 121),(R Z4444 u112 112)⟩,⟨⟨(R u91 Z967 91),Z7060,(R u91 Z967 91),(R u91 Z967 91)⟩,(R u101 Z1935 101),Z3378,(R Z4753 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4822 u8 8) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u85 Z1070 85),Z7142,(R u85 Z1070 85),(R u85 Z1070 85)⟩,Z2011,Z3470⟩,⟨⟨Z287,Z6018,Z287,Z287⟩,Z1307,(R u47 Z2401 47),Z3810⟩,⟨⟨(R u91 Z557 91),Z6451,(R u91 Z557 91),(R u91 Z557 91)⟩,Z1531,(R (R Z2800 u117 117) u120 120),(R Z4176 u120 120)⟩,⟨⟨Z761,Z6830,Z761,Z761⟩,Z1788,(R (R Z3184 u46 46) u64 64),(R Z4540 u120 120)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R (R Z4898 u8 8) u120 120) u124 124),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u85 Z1130 85),Z7350,(R u85 Z1130 85),(R u85 Z1130 85)⟩,(R u121 Z2109 121),Z3570⟩,⟨⟨(R Z348 u69 69),Z6066,(R Z348 u69 69),(R Z348 u69 69)⟩,(R u91 Z1389 91),(R (R Z2567 u18 18) u52 52),Z3861⟩,⟨⟨Z618,Z6534,Z618,Z618⟩,(R u27 Z1566 27),(R u57 Z2923 57),Z4276⟩,⟨⟨(R Z801 u8 8),Z6922,(R Z801 u8 8),(R Z801 u8 8)⟩,(R u116 Z1850 116),Z3211,Z4648⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5221,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z7444,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,(R u108 Z2253 108),Z3633⟩,⟨⟨Z393,Z6136,Z393,Z393⟩,(R u91 Z1425 91),(R u119 (R u116 Z2621 116) 119),(R Z3984 u8 8)⟩,⟨⟨(R u10 Z672 10),Z6720,(R u10 Z672 10),(R u10 Z672 10)⟩,Z1620,(R u121 Z2978 121),Z4364⟩,⟨⟨(R u82 Z922 82),Z6984,(R u82 Z922 82),(R u82 Z922 82)⟩,(R u37 Z1881 37),Z3327,(R Z4724 u124 124)⟩⟩,⟨⟨⟨Z185,Z5956,Z185,Z185⟩,⟨Z1230,Z7688,Z1230,Z1230⟩,(R u110 Z2362 110),Z3694⟩,⟨⟨(R Z455 u74 74),Z6301,(R Z455 u74 74),(R Z455 u74 74)⟩,Z1504,(R (R (R u116 Z2698 116) u120 120) u124 124),(R Z4048 u8 8)⟩,⟨⟨(R u110 Z713 110),Z6769,(R u110 Z713 110),(R u110 Z713 110)⟩,(R u101 (R u65 Z1692 65) 101),Z3105,(R Z4460 u124 124)⟩,⟨⟨Z995,Z7073,Z995,Z995⟩,(R u110 (R u101 Z1939 101) 110),Z3385,(R (R Z4761 u8 8) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4842 u8 8) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z7297,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,(R (R Z2034 u8 8) u38 38),Z3486⟩,⟨⟨(R Z298 u69 69),Z6041,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1356 u74 74),(R u47 Z2408 47),Z3817⟩,⟨⟨(R u10 Z567 10),Z6458,(R u10 Z567 10),(R u10 Z567 10)⟩,Z1538,(R Z2804 u117 117),Z4220⟩,⟨⟨(R Z774 u111 111),Z6845,(R Z774 u111 111),(R Z774 u111 111)⟩,Z1813,(R u110 Z3192 110),(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5066 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z1140 82),Z7362,(R u82 Z1140 82),(R u82 Z1140 82)⟩,(R u10 Z2137 10),Z3579⟩,⟨⟨Z380,Z6071,Z380,Z380⟩,(R u27 Z1395 27),(R u82 Z2574 82),Z3866⟩,⟨⟨Z642,Z6558,Z642,Z642⟩,(R u91 Z1584 91),(R u121 Z2940 121),Z4308⟩,⟨⟨Z811,Z6934,Z811,Z811⟩,(R u108 Z1855 108),(R u128 (R u119 Z3246 119) 128),(R Z4668 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5436 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1201,Z7458,Z1201,Z1201⟩,(R (R (R u108 Z2272 108) u112 112) u124 124),Z3644⟩,⟨⟨Z400,Z6160,Z400,Z400⟩,Z1447,(R u116 Z2630 116),(R Z4000 u8 8)⟩,⟨⟨(R u10 Z677 10),Z6728,(R u10 Z677 10),(R u10 Z677 10)⟩,(R u128 Z1636 128),(R u121 Z2982 121),Z4384⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z6998,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,(R u101 Z1890 101),Z3351,(R Z4736 u8 8)⟩⟩,⟨⟨⟨Z190,Z5968,Z190,Z190⟩,⟨Z1241,Z7702,Z1241,Z1241⟩,(R (R u110 Z2376 110) u112 112),Z3752⟩,⟨⟨(R u10 Z475 10),Z6314,(R u10 Z475 10),(R u10 Z475 10)⟩,Z1509,Z2753,(R Z4096 u112 112)⟩,⟨⟨Z726,Z6781,Z726,Z726⟩,Z1712,(R u57 Z3116 57),Z4480⟩,⟨⟨(R u82 Z1018 82),Z7108,(R u82 Z1018 82),(R u82 Z1018 82)⟩,(R u37 Z1959 37),Z3413,(R Z4769 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z4857 u8 8),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨Z1111,Z7332,Z1111,Z1111⟩,(R Z2060 u120 120),Z3515⟩,⟨⟨(R Z324 u8 8),Z6053,(R Z324 u8 8),(R Z324 u8 8)⟩,(R u91 Z1378 91),(R u57 Z2503 57),Z3830⟩,⟨⟨Z596,Z6481,Z596,Z596⟩,Z1542,(R (R u119 (R Z2855 u117 117) 119) u120 120),(R Z4240 u120 120)⟩,⟨⟨Z781,Z6886,Z781,Z781⟩,Z1818,(R u128 Z3197 128),(R Z4580 u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5113,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1156,Z7424,Z1156,Z1156⟩,(R u110 (R u108 Z2155 108) 110),Z3602⟩,⟨⟨Z384,Z6110,Z384,Z384⟩,(R u27 Z1399 27),(R u116 Z2581 116),Z3876⟩,⟨⟨Z656,Z6590,Z656,Z656⟩,(R u91 Z1591 91),(R u57 Z2948 57),Z4332⟩,⟨⟨(R Z825 u112 112),Z6943,(R Z825 u112 112),(R Z825 u112 112)⟩,(R u116 Z1860 116),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z4684 u124 124)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5487,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1208,Z7635,Z1208,Z1208⟩,(R u47 (R u37 Z2287 37) 47),Z3663⟩,⟨⟨Z404,Z6250,Z404,Z404⟩,(R u85 Z1482 85),(R u116 Z2676 116),(R Z4020 u8 8)⟩,⟨⟨Z685,Z6737,Z685,Z685⟩,(R u128 Z1645 128),(R u57 (R u27 Z3014 27) 57),Z4424⟩,⟨⟨(R u27 Z941 27),Z7053,(R u27 Z941 27),(R u27 Z941 27)⟩,(R u101 Z1898 101),Z3372,(R (R Z4747 u8 8) u120 120)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z5983,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R Z1253 u120 120),Z7745,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u110 Z2380 110),Z3762⟩,⟨⟨(R u27 Z518 27),Z6319,(R u27 Z518 27),(R u27 Z518 27)⟩,Z1518,Z2764,Z4116⟩,⟨⟨(R u47 Z739 47),Z6785,(R u47 Z739 47),(R u47 Z739 47)⟩,(R Z1737 u38 38),(R u121 Z3143 121),(R Z4500 u120 120)⟩,⟨⟨(R u82 Z1027 82),Z7118,(R u82 Z1027 82),(R u82 Z1027 82)⟩,(R u37 Z1971 37),Z3441,(R (R Z4777 u8 8) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4803 u8 8),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z7129,Z1032,Z1032⟩,(R u119 (R u101 Z1996 101) 119),Z3449⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z5996,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,(R u121 (R u91 Z1284 91) 121),(R u47 Z2388 47),Z3786⟩,⟨⟨(R u91 Z550 91),Z6340,(R u91 Z550 91),(R u91 Z550 91)⟩,Z1527,(R Z2777 u38 38),Z4156⟩,⟨⟨Z753,Z6821,Z753,Z753⟩,Z1765,(R Z3180 u64 64),Z4520⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4885 u8 8) u112 112) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R u82 Z1127 82) 85),Z7343,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,(R u57 Z2070 57),Z3563⟩,⟨⟨Z336,Z6062,Z336,Z336⟩,(R u91 Z1384 91),(R Z2562 u52 52),Z3858⟩,⟨⟨(R u108 Z610 108),Z6502,(R u108 Z610 108),(R u108 Z610 108)⟩,(R u27 Z1559 27),(R (R (R Z2881 u52 52) u55 55) u64 64),Z4264⟩,⟨⟨Z796,Z6898,Z796,Z796⟩,(R u108 Z1846 108),Z3202,(R Z4612 u124 124)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5212,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 Z1186 85),Z7435,(R u85 Z1186 85),(R u85 Z1186 85)⟩,(R u108 Z2205 108),Z3619⟩,⟨⟨Z390,Z6130,Z390,Z390⟩,(R u91 Z1421 91),(R u82 Z2586 82),Z3884⟩,⟨⟨(R Z669 u69 69),Z6715,(R Z669 u69 69),(R Z669 u69 69)⟩,Z1606,(R u57 Z2954 57),Z4352⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z6979,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,(R u37 Z1878 37),Z3319,(R (R Z4712 u120 120) u124 124)⟩⟩,⟨⟨⟨Z172,Z5953,Z172,Z172⟩,⟨Z1219,Z7652,Z1219,Z1219⟩,(R u110 (R u101 Z2311 101) 110),Z3690⟩,⟨⟨(R u1 Z424 1),Z6260,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1501,(R (R (R u116 Z2695 116) u120 120) u124 124),(R (R Z4036 u8 8) u120 120)⟩,⟨⟨(R u110 Z706 110),Z6764,(R u110 Z706 110),(R u110 Z706 110)⟩,Z1653,(R (R (R Z3073 u44 44) u52 52) u64 64),Z4448⟩,⟨⟨(R u91 Z971 91),Z7065,(R u91 Z971 91),(R u91 Z971 91)⟩,(R u110 (R u101 Z1936 101) 110),Z3380,(R Z4754 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4827 u8 8),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z7149,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,Z2028,Z3472⟩,⟨⟨(R Z295 u69 69),Z6020,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1329 u18 18),(R u47 Z2404 47),Z3811⟩,⟨⟨(R u91 Z558 91),Z6452,(R u91 Z558 91),(R u91 Z558 91)⟩,Z1533,(R (R Z2801 u117 117) u120 120),(R Z4180 u124 124)⟩,⟨⟨Z764,Z6831,Z764,Z764⟩,Z1791,(R u128 Z3186 128),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4899 u8 8) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1131 85),Z7353,(R u85 Z1131 85),(R u85 Z1131 85)⟩,Z2112,Z3572⟩,⟨⟨(R Z349 u69 69),Z6068,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u91 Z1392 91),(R u116 Z2568 116),Z3862⟩,⟨⟨Z621,Z6536,Z621,Z621⟩,(R u27 Z1570 27),(R u57 Z2929 57),(R Z4288 u112 112)⟩,⟨⟨(R Z803 u8 8),Z6923,(R Z803 u8 8),(R Z803 u8 8)⟩,(R u116 (R u108 Z1852 108) 116),(R (R Z3233 u55 55) u64 64),(R Z4652 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5273 u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u119 (R u85 Z1190 85) 119),Z7445,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,(R u108 Z2264 108),Z3635⟩,⟨⟨Z394,Z6138,Z394,Z394⟩,(R u91 Z1426 91),(R u116 Z2623 116),(R Z3988 u8 8)⟩,⟨⟨Z673,Z6721,Z673,Z673⟩,Z1623,(R u121 Z2979 121),Z4368⟩,⟨⟨(R u82 Z924 82),Z6989,(R u82 Z924 82),(R u82 Z924 82)⟩,(R u37 Z1885 37),Z3337,(R Z4728 u124 124)⟩⟩,⟨⟨⟨Z186,Z5958,Z186,Z186⟩,⟨Z1233,Z7689,Z1233,Z1233⟩,(R u110 Z2365 110),Z3696⟩,⟨⟨(R u10 Z463 10),Z6302,(R u10 Z463 10),(R u10 Z463 10)⟩,Z1505,(R (R (R u116 Z2699 116) u120 120) u124 124),Z4064⟩,⟨⟨(R u110 Z717 110),Z6770,(R u110 Z717 110),(R u110 Z717 110)⟩,(R u101 (R u65 Z1698 65) 101),(R u57 Z3106 57),Z4464⟩,⟨⟨Z1006,Z7074,Z1006,Z1006⟩,(R u110 (R u101 Z1940 101) 110),Z3386,(R (R Z4764 u8 8) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R (R Z4845 u8 8) u120 120),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨Z1095,Z7298,Z1095,Z1095⟩,(R (R Z2035 u8 8) u38 38),Z3508⟩,⟨⟨Z300,Z6042,Z300,Z300⟩,(R u27 Z1364 27),(R u47 Z2444 47),Z3823⟩,⟨⟨(R u10 Z576 10),Z6460,(R u10 Z576 10),(R u10 Z576 10)⟩,Z1539,(R u119 Z2850 119),Z4224⟩,⟨⟨(R Z775 u111 111),Z6848,(R Z775 u111 111),(R Z775 u111 111)⟩,Z1814,Z3193,Z4568⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5069 u120 120),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1141,Z7367,Z1141,Z1141⟩,(R u110 (R u108 Z2144 108) 110),Z3589⟩,⟨⟨Z381,Z6072,Z381,Z381⟩,(R u27 Z1396 27),(R u116 Z2578 116),Z3868⟩,⟨⟨Z643,Z6560,Z643,Z643⟩,(R u91 Z1585 91),(R u121 Z2945 121),Z4312⟩,⟨⟨Z814,Z6936,Z814,Z814⟩,(R u116 Z1856 116),(R u128 Z3294 128),(R Z4672 u112 112)⟩⟩,⟨⟨⟨Z139,(R Z5447 u112 112),Z139,Z139⟩,⟨Z1202,Z7465,Z1202,Z1202⟩,(R (R (R u108 Z2274 108) u112 112) u124 124),Z3645⟩,⟨⟨Z401,Z6234,Z401,Z401⟩,Z1470,(R u119 Z2632 119),(R Z4004 u8 8)⟩,⟨⟨Z679,Z6732,Z679,Z679⟩,Z1640,(R Z2998 u124 124),Z4392⟩,⟨⟨(R u82 (R Z932 u81 81) 82),Z7001,(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,(R u101 Z1891 101),Z3352,(R Z4740 u8 8)⟩⟩,⟨⟨⟨Z191,Z5972,Z191,Z191⟩,⟨Z1244,Z7709,Z1244,Z1244⟩,(R (R u110 Z2377 110) u112 112),Z3756⟩,⟨⟨(R u10 Z480 10),Z6316,(R u10 Z480 10),(R u10 Z480 10)⟩,Z1510,Z2754,Z4100⟩,⟨⟨(R u47 Z728 47),Z6782,(R u47 Z728 47),(R u47 Z728 47)⟩,Z1726,(R u57 Z3123 57),(R Z4488 u112 112)⟩,⟨⟨(R u116 (R u82 Z1019 82) 116),Z7109,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,(R u47 (R u37 Z1960 37) 47),Z3415,(R Z4771 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4861 u8 8) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1115,Z7333,Z1115,Z1115⟩,(R (R Z2061 u112 112) u120 120),Z3543⟩,⟨⟨Z326,Z6054,Z326,Z326⟩,(R u91 Z1379 91),(R (R Z2537 u81 81) u117 117),Z3833⟩,⟨⟨(R u108 Z598 108),Z6482,(R u108 Z598 108),(R u108 Z598 108)⟩,Z1545,(R (R u119 (R Z2856 u117 117) 119) u120 120),(R Z4244 u124 124)⟩,⟨⟨Z784,Z6889,Z784,Z784⟩,Z1819,(R u128 (R u110 Z3198 110) 128),Z4584⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5120 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1170 u21 21) u55 55),Z7425,(R (R Z1170 u21 21) u55 55),(R (R Z1170 u21 21) u55 55)⟩,Z2170,Z3603⟩,⟨⟨Z385,Z6112,Z385,Z385⟩,(R u27 Z1401 27),(R u116 (R u82 Z2582 82) 116),Z3879⟩,⟨⟨Z660,Z6592,Z660,Z660⟩,(R u91 Z1592 91),(R u57 Z2949 57),Z4336⟩,⟨⟨(R Z826 u112 112),Z6971,(R Z826 u112 112),(R Z826 u112 112)⟩,(R u116 (R u108 Z1861 108) 116),(R u128 (R (R Z3314 u112 112) u120 120) 128),Z4688⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z5490 u112 112) u120 120),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1210,Z7640,Z1210,Z1210⟩,(R u47 (R u37 Z2290 37) 47),Z3665⟩,⟨⟨Z405,Z6252,Z405,Z405⟩,(R u85 Z1487 85),(R u116 Z2677 116),(R (R Z4024 u8 8) u112 112)⟩,⟨⟨(R u10 Z688 10),Z6738,(R u10 Z688 10),(R u10 Z688 10)⟩,(R u128 Z1647 128),(R u57 (R u27 Z3015 27) 57),Z4428⟩,⟨⟨(R u27 Z945 27),Z7056,(R u27 Z945 27),(R u27 Z945 27)⟩,(R (R u101 (R Z1904 u69 69) 101) u117 117),Z3373,(R Z4749 u8 8)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z5986,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7773,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R (R u110 Z2381 110) u112 112),Z3763⟩,⟨⟨(R u27 Z522 27),Z6320,(R u27 Z522 27),(R u27 Z522 27)⟩,Z1519,Z2766,Z4140⟩,⟨⟨(R u47 Z742 47),Z6790,(R u47 Z742 47),(R u47 Z742 47)⟩,Z1759,(R u121 Z3144 121),(R Z4504 u124 124)⟩,⟨⟨(R u116 (R u82 Z1028 82) 116),Z7119,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,(R u47 (R u37 Z1973 37) 47),Z3443,(R Z4778 u8 8)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21971 ok21971)
