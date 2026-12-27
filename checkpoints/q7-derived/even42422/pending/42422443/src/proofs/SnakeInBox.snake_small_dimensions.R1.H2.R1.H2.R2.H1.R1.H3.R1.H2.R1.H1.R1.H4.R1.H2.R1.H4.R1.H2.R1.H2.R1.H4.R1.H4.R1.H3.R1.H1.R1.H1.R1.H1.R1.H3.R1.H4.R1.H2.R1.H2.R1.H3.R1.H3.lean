import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s36953 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277149) (lf 57349) (lf 57349)) (node (lf 1941677) (lf 810733704497758236) (lf 1941677) (lf 1941677)) (node (lf 14295916691) (lf 1112519962461585468) (lf 14295916691) (lf 14295916691)) (node (lf 8657952873) (lf 8560289152679581302844) (lf 8657952873) (lf 8657952873))) (node (node (lf 95118293082253) (lf 116561319952468) (lf 95118293082253) (lf 95118293082253)) (node (lf 2023615) (lf 900806797361922076) (lf 2023615) (lf 2023615)) (node (lf 68725987057749) (lf 1153057309863182440) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315284712) (lf 1071978764487606352) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10404224882845128286226) (lf 878300894658461736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557138589) (lf 9150611973642008690728) (lf 106115557138589) (lf 106115557138589)) (node (lf 15101313244) (lf 8707908112678497615880) (lf 15101313244) (lf 15101313244)) (lf 140203773386943)) (node (node (lf 811043) (lf 1116999922454822970) (lf 811043) (lf 811043)) (node (lf 98531217821735768159698950) (lf 1112516660436992008) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136904835916005) (lf 8117414153830718210074) (lf 136904835916005) (lf 136904835916005)) (lf 3162395))) (node (node (node (lf 1335435) (lf 3195245) (lf 1335435) (lf 1335435)) (node (lf 11745468585) (lf 1026913083681701928) (lf 11745468585) (lf 11745468585)) (node (lf 16443482325) (lf 1062957276212330564) (lf 16443482325) (lf 16443482325)) (node (lf 2007267) (lf 990899676335702084) (lf 2007267) (lf 2007267))) (node (node (lf 1237139) (lf 878294296514854936) (lf 1237139) (lf 1237139)) (node (lf 16711622837) (lf 8412490002516081475612) (lf 16711622837) (lf 16711622837)) (node (lf 9298167940976811344028) (lf 7231817306008113594376) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846250171) (lf 9445795936206219739228) (lf 16846250171) (lf 16846250171))) (node (node (lf 33537051025421) (lf 837764098019508268) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523358271) (lf 9297996781644673400884) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971973) (lf 7231970430594467725324) (lf 59930430971973) (lf 59930430971973)) (lf 8658067553)) (node (node (lf 125356406571176) (lf 123158725681248) (lf 125356406571176) (lf 125356406571176)) (node (lf 127556839325832) (lf 98415686582284) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 8191246166121964421146) (lf 1925227) (lf 1925227)) (lf 3195179))) (node (node (node (lf 11208302727) (lf 3473785) (lf 11208302727) (lf 11208302727)) (node (lf 434227) (lf 1135009370343440442) (lf 434227) (lf 434227)) (node (lf 9076798001593970114710) (lf 1071965570347876403) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121131109) (lf 8781695121958818873412) (lf 8121131109) (lf 8121131109))) (node (node (lf 116558702772370) (lf 756690508633669660) (lf 116558702772370) (lf 116558702772370)) (node (lf 1126003273486450842) (lf 1008916278163537948) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 123710025097375) (lf 8781496930589865377800) (lf 123710025097375) (lf 123710025097375)) (lf 141304224768221)) (node (node (lf 121508719730829) (lf 878300895061114926) (lf 121508719730829) (lf 121508719730829)) (node (lf 1581121) (lf 1035951073020133472) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 9445615748240659480588) (lf 15638241477) (lf 15638241477)) (lf 141304224555201)) (node (node (lf 10920940896786378440712) (lf 1008923977362178134) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1695883) (lf 846761396367941658) (lf 1695883) (lf 1695883)) (node (lf 8389500973) (lf 8707863086577828479002) (lf 8389500973) (lf 8389500973)) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 107212585435160) (lf 110511187435657) (lf 110511187435657)) (node (lf 16443220149) (lf 6198808653873847435288) (lf 16443220149) (lf 16443220149)) (node (lf 6376104027) (lf 140749501890640) (lf 6376104027) (lf 6376104027)) (node (lf 16443547861) (lf 8560289158177139441734) (lf 16443547861) (lf 16443547861))) (node (node (lf 14429642887) (lf 1026906486276390940) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311917) (lf 9372080982320913285148) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 9445624753240890982408) (lf 794719) (lf 794719)) (lf 9445872513900345131196)) (node (node (lf 4362330141) (lf 1008913530995081268) (lf 4362330141) (lf 4362330141)) (node (lf 1859779) (lf 1112473779482869768) (lf 1859779) (lf 1859779)) (node (lf 9076870068535266394310) (lf 8707854071681992327180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227913)) (node (node (lf 128105521160329) (lf 1135032459752079460) (lf 128105521160329) (lf 128105521160329)) (node (lf 6376005711) (lf 882808893070671932) (lf 6376005711) (lf 6376005711)) (node (lf 8523735143) (lf 8191246184813662093372) (lf 8523735143) (lf 8523735143)) (lf 3195211)))) (node (node (node (node (lf 155655) (lf 3211615) (lf 155655) (lf 155655)) (node (lf 12684992653) (lf 963856091828633628) (lf 12684992653) (lf 12684992653)) (node (lf 1744981) (lf 1112497972765573188) (lf 1744981) (lf 1744981)) (node (lf 7315726417) (lf 8707908141265799938108) (lf 7315726417) (lf 7315726417))) (node (node (lf 918828891648401546) (lf 123158389719136) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4362543157) (lf 9371657643955939688476) (lf 4362543157) (lf 4362543157)) (node (lf 12839366271999406669852) (lf 5682227753418909384712) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153058410315186360) (lf 1153049056546455632) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 102815008792731) (lf 109964250382376) (lf 102815008792731) (lf 102815008792731)) (node (lf 139101174472861) (lf 900818893063749676) (lf 139101174472861) (lf 139101174472861)) (node (lf 6913040483) (lf 9445795890026731372552) (lf 6913040483) (lf 6913040483)) (lf 9445881518900173848766)) (node (node (lf 15369314467) (lf 109964250579008) (lf 15369314467) (lf 15369314467)) (node (lf 7896134315035445444742) (lf 1071931486091722760) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915945) (lf 8781496940485470027802) (lf 136904835915945) (lf 136904835915945)) (lf 3326235))) (node (node (node (lf 1597603) (lf 3441009) (lf 1597603) (lf 1597603)) (node (lf 11745435793) (lf 1008900884195442732) (lf 11745435793) (lf 11745435793)) (node (lf 5839151175) (lf 1112519962998456388) (lf 5839151175) (lf 5839151175)) (node (lf 2023651) (lf 1071964470836330564) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 109964250251288) (lf 14161207443) (lf 14161207443)) (node (lf 16711622825) (lf 900815593455075356) (lf 16711622825) (lf 16711622825)) (node (lf 1826911) (lf 8191047997842755108872) (lf 1826911) (lf 1826911)) (node (lf 70926889492573) (lf 8781713156148537688168) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6241361933) (lf 109964250415148) (lf 6241361933) (lf 6241361933)) (node (lf 8523341855) (lf 1035937877941076026) (lf 8523341855) (lf 8523341855)) (node (lf 13134604257418583777378) (lf 8191201122429109239820) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 8658034753)) (node (node (lf 11342766243) (lf 136352864755832) (lf 11342766243) (lf 11342766243)) (node (lf 745539) (lf 1112510063635562508) (lf 745539) (lf 745539)) (node (lf 909419) (lf 9445624763136495632410) (lf 909419) (lf 909419)) (lf 3424565))) (node (node (node (lf 891803995751907463) (lf 3391869) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 1482931) (lf 1135012668878323776) (lf 1482931) (lf 1482931)) (node (lf 8120967255) (lf 120958292295760) (lf 8120967255) (lf 8120967255)) (node (lf 8389566549) (lf 9445804930211334963268) (lf 8389566549) (lf 8389566549))) (node (node (lf 1237015) (lf 878300893853155356) (lf 1237015) (lf 1237015)) (node (lf 35738222026797) (lf 9150539909450900865052) (lf 35738222026797) (lf 35738222026797)) (node (lf 8265145767599913156766) (lf 8117450172732132589576) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139105067049149)) (node (node (lf 6375596059) (lf 963877534318641198) (lf 6375596059) (lf 6375596059)) (node (lf 12953575613) (lf 1117019164847833190) (lf 12953575613) (lf 12953575613)) (node (lf 16443547845) (lf 8560181039900245147660) (lf 16443547845) (lf 16443547845)) (lf 1157564759124213952)) (node (node (lf 15637749927) (lf 1135024766928781398) (lf 15637749927) (lf 15637749927)) (node (lf 1794187) (lf 891811142845382682) (lf 1794187) (lf 1794187)) (node (lf 139104127590605) (lf 8781713113267584204826) (lf 139104127590605) (lf 139104127590605)) (lf 3547567))) (node (node (node (lf 900803498022609030) (lf 86871082819614) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 516135) (lf 6862900447727854010392) (lf 516135) (lf 516135)) (node (lf 6376087579) (lf 1062970470351863900) (lf 6376087579) (lf 6376087579)) (node (lf 1040503) (lf 8707908146763358076998) (lf 1040503) (lf 1040503))) (node (node (lf 1677910025) (lf 1135014318951071772) (lf 1677910025) (lf 1677910025)) (node (lf 68723570810909) (lf 9371954882630858309662) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510321745) (lf 1062924286098538504) (lf 6510321745) (lf 6510321745)) (lf 9445872510601273245884)) (node (node (lf 6510092319) (lf 1116999922052169780) (lf 6510092319) (lf 6510092319)) (node (lf 1459221259480481796) (lf 882803942382665736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870067985174806694) (lf 8707863078881247084556) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195149)) (node (node (lf 1342104577880981538) (lf 1117019164512288870) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449731143) (lf 990895284127760444) (lf 7449731143) (lf 7449731143)) (node (lf 61030076833839) (lf 9445624781828193304636) (lf 61030076833839) (lf 61030076833839)) (lf 3342667)))) (node (node (node (node (lf 548883) (lf 3342687) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 774706006990356510) (lf 1433647) (lf 1433647)) (node (lf 7852499029) (lf 135802840023108) (lf 7852499029) (lf 7852499029)) (node (lf 1657395038999347280) (lf 9445795918614033694780) (lf 1657395038999347280) (lf 1657395038999347280))) (node (node (lf 148439304486918) (lf 126456924602470) (lf 148439304486918) (lf 148439304486918)) (node (lf 4362543145) (lf 8486258964412544385052) (lf 4362543145) (lf 4362543145)) (node (lf 123709890928845) (lf 630578719991365640) (lf 123709890928845) (lf 123709890928845)) (node (lf 8523833403) (lf 8560289170271767347292) (lf 8523833403) (lf 8523833403))) (node (node (lf 8043492070650799079562) (lf 1026913083346157608) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 7084401006900703232156) (lf 9297996777246626889772) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15772475619) (lf 7305604284502109274124) (lf 15772475619) (lf 15772475619)) (lf 8658083965)) (node (node (lf 12148121769) (lf 1026926277485690944) (lf 12148121769) (lf 12148121769)) (node (lf 128106595147973) (lf 1112492471449255948) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108474212521) (lf 8117450182627737239578) (lf 128108474212521) (lf 128108474212521)) (lf 3277089))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 12953428113) (lf 864790094165835828) (lf 12953428113) (lf 12953428113)) (node (lf 122609976631495) (lf 135802974240838) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 8707854102468317904964) (lf 2056403) (lf 2056403))) (node (node (lf 14295441555) (lf 1026904287253135384) (lf 14295441555) (lf 14295441555)) (node (lf 4094124059) (lf 9297969746852769595420) (lf 4094124059) (lf 4094124059)) (node (lf 53332690001951) (lf 9445426594857286320136) (lf 53332690001951) (lf 53332690001951)) (lf 68727329366077)) (node (node (lf 12684861595) (lf 1026915282369413164) (lf 12684861595) (lf 12684861595)) (node (lf 17114341567) (lf 9298167925027583557696) (lf 17114341567) (lf 17114341567)) (node (lf 15638241507) (lf 9445579719443640451084) (lf 15638241507) (lf 15638241507)) (lf 141304359002361)) (node (node (lf 15503515811) (lf 963886881576763476) (lf 15503515811) (lf 15503515811)) (node (lf 1695949) (lf 1062926485121556492) (lf 1695949) (lf 1695949)) (node (lf 16040943843) (lf 1062934181703188506) (lf 16040943843) (lf 16040943843)) (lf 3408183))) (node (node (node (lf 1188972292462395396) (lf 3359103) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 1482805) (lf 136352864796792) (lf 1482805) (lf 1482805)) (node (lf 6510256153) (lf 135805256138832) (lf 6510256153) (lf 6510256153)) (node (lf 7852433461) (lf 1062958370958999622) (lf 7852433461) (lf 7852433461))) (node (node (lf 10268893331) (lf 109961632899100) (lf 10268893331) (lf 10268893331)) (node (lf 33539064504349) (lf 9150593952646429409308) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371950412022486253726) (lf 8781532959386884407304) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224653533)) (node (node (lf 6375596059) (lf 1116999921649516590) (lf 6375596059) (lf 6375596059)) (node (lf 17248559289) (lf 9150593984532266614870) (lf 17248559289) (lf 17248559289)) (node (lf 108203214782563847118798886) (lf 990868890010124300) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195139)) (node (node (lf 1384585) (lf 1035951072684589152) (lf 1384585) (lf 1384585)) (node (lf 15906480325) (lf 1112510064575086618) (lf 15906480325) (lf 15906480325)) (node (lf 1135037413930598572) (lf 8117450201319434911804) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3260741))) (node (node (node (lf 1155211) (lf 107213927612460) (lf 1155211) (lf 1155211)) (node (lf 1515687) (lf 1117002668952191000) (lf 1515687) (lf 1515687)) (node (lf 14832853147) (lf 1112516666208354398) (lf 14832853147) (lf 14832853147)) (node (lf 2089207) (lf 9445795924111591833670) (lf 2089207) (lf 2089207))) (node (node (lf 10268893321) (lf 837756401438113822) (lf 10268893321) (lf 10268893321)) (node (lf 95509714830349899516968988) (lf 9297969753449839362088) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510321745) (lf 8560280116893024223240) (lf 6510321745) (lf 6510321745)) (lf 115457138711704186634747966)) (node (node (lf 6510092313) (lf 109964250529850) (lf 6510092313) (lf 6510092313)) (node (lf 954875284611965122) (lf 891787500996575240) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 57731273498665) (lf 8781695091172493295628) (lf 57731273498665) (lf 57731273498665)) (lf 3326221)) (node (node (lf 1342130966965370914) (lf 1144050657881211000) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 909391) (lf 1044938474622779443) (lf 909391) (lf 909391)) (node (lf 1144045712696983726) (lf 1062952873400860732) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3260753)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 7449468967) (lf 109961767157790) (lf 7449468967) (lf 7449468967)) (node (lf 14832804051) (lf 1112511166905303108) (lf 14832804051) (lf 14832804051)) (node (lf 1007667) (lf 8560181070686570725444) (lf 1007667) (lf 1007667))) (node (node (lf 9731940489) (lf 139647641542782) (lf 9731940489) (lf 9731940489)) (node (lf 8120639529) (lf 6862963500321660567580) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717709) (lf 8707493781512778776584) (lf 139103053717709) (lf 139103053717709)) (node (lf 16980598971) (lf 8707908158857985982556) (lf 16980598971) (lf 16980598971))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 9298023808193998979228) (lf 1135017068803883052) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 59930430972003) (lf 8559982881516640485388) (lf 59930430972003) (lf 59930430972003)) (lf 8658083905)) (node (node (lf 98967590600866) (lf 1135014321366990912) (lf 98967590600866) (lf 98967590600866)) (node (lf 127556839325892) (lf 891811141905858572) (lf 127556839325892) (lf 127556839325892)) (node (lf 1049465172316979368) (lf 8781532969282489057306) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3424553))) (node (node (node (lf 188423) (lf 3375481) (lf 188423) (lf 188423)) (node (lf 95669055717520) (lf 864793392700719162) (lf 95669055717520) (lf 95669055717520)) (node (lf 1108007568553951430) (lf 1112511167039520838) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1728691) (lf 8707863109667572662340) (lf 1728691) (lf 1728691))) (node (node (lf 14295474329) (lf 1135014318682636312) (lf 14295474329) (lf 14295474329)) (node (lf 138001394393243) (lf 9150422815860589019164) (lf 138001394393243) (lf 138001394393243)) (node (lf 105784551419033653416149022) (lf 8117414143935113560072) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 114852675792889672658288700)) (node (node (lf 121508719730843) (lf 1116999921515298860) (lf 121508719730843) (lf 121508719730843)) (node (lf 12819226783) (lf 1008922878186094676) (lf 12819226783) (lf 12819226783)) (node (lf 130307766132933) (lf 8191237151226128269324) (lf 130307766132933) (lf 130307766132933)) (lf 141304358969537)) (node (node (lf 8486285992611741450374) (lf 1035944475614822484) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679499) (lf 1071933684510515212) (lf 1679499) (lf 1679499)) (node (lf 8389501035) (lf 8560280126788628873242) (lf 8389501035) (lf 8389501035)) (lf 3178813))) (node (node (node (lf 110510650499207) (lf 3473791) (lf 110510650499207) (lf 110510650499207)) (node (lf 12685090997) (lf 1135030261064368224) (lf 12685090997) (lf 12685090997)) (node (lf 12691900407449786155032) (lf 135805524607056) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 16712114357) (lf 8560280150977884684358) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671546515) (lf 963856091493089308) (lf 10671546515) (lf 10671546515)) (node (lf 35738221977645) (lf 9150611967044938924060) (lf 35738221977645) (lf 35738221977645)) (node (lf 70925010329693) (lf 8191246156226359771144) (lf 70925010329693) (lf 70925010329693)) (lf 139104664527037)) (node (node (lf 122056462254230) (lf 878304193998700596) (lf 122056462254230) (lf 122056462254230)) (node (lf 581699) (lf 9150621013826612281444) (lf 581699) (lf 581699)) (node (lf 131407277777063) (lf 1071933684510752780) (lf 131407277777063) (lf 131407277777063)) (lf 3547567)) (node (node (lf 15637749897) (lf 1035953267949748324) (lf 15637749897) (lf 15637749897)) (node (lf 15906480269) (lf 1062947928685772826) (lf 15906480269) (lf 15906480269)) (node (lf 1135037413527748780) (lf 8781532987974186729532) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3211591))) (node (node (node (lf 147336437276676) (lf 105562781081664) (lf 147336437276676) (lf 147336437276676)) (node (lf 1466535) (lf 9150539907251877609496) (lf 1466535) (lf 1466535)) (node (lf 14698569883) (lf 1062977062656868403) (lf 14698569883) (lf 14698569883)) (node (lf 8658034793) (lf 1071977664975962192) (lf 8658034793) (lf 8658034793))) (node (node (lf 32437673631771) (lf 1026927928028200990) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399665325) (lf 1026930677478359080) (lf 103916399665325) (lf 103916399665325)) (node (lf 1056865) (lf 8560289124092278980616) (lf 1056865) (lf 1056865)) (lf 141304358985951)) (node (node (lf 1297089473536049176) (lf 1026922978950807610) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1630279) (lf 74774777298952) (lf 1630279) (lf 1630279)) (node (lf 8121032805) (lf 9445804899425009385484) (lf 8121032805) (lf 8121032805)) (lf 3260687)) (node (node (lf 7315234829) (lf 1008889889079164952) (lf 7315234829) (lf 7315234829)) (node (lf 184724396580942) (lf 1062952878165819452) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 8560280145480326545468) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3227993))))) (node (node (node (node (node (lf 155653) (lf 3293533) (lf 155653) (lf 155653)) (node (lf 12684992653) (lf 837755302262030364) (lf 12684992653) (lf 12684992653)) (node (lf 14698602707) (lf 1153024870713393212) (lf 14698602707) (lf 14698602707)) (node (lf 7449944145) (lf 8707863105269526151228) (lf 7449944145) (lf 7449944145))) (node (node (lf 112711552868493) (lf 117660831580246) (lf 112711552868493) (lf 112711552868493)) (node (lf 1368215) (lf 7895918118056491204636) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 1071986461069115443) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 1153043558988234832) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10404368998033204142098) (lf 878304193193394216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472885) (lf 9150620980841263448104) (lf 139101174472885) (lf 139101174472885)) (node (lf 140752589668572) (lf 8781695088973470040072) (lf 140752589668572) (lf 140752589668572)) (lf 9445881521099734106334)) (node (node (lf 1368227) (lf 1135014320964337722) (lf 1368227) (lf 1368227)) (node (lf 127008023060679) (lf 1062947927477813256) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108608659657) (lf 8191201130125690634266) (lf 128108608659657) (lf 128108608659657)) (lf 3195163))) (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 12953444525) (lf 1035920282936459304) (lf 12953444525) (lf 12953444525)) (node (lf 16443416773) (lf 1112518863486812228) (lf 16443416773) (lf 16443416773)) (node (lf 2007251) (lf 999906875724660804) (lf 2007251) (lf 2007251))) (node (node (lf 1269907) (lf 878296495538143256) (lf 1269907) (lf 1269907)) (node (lf 12953526425) (lf 8486276978811053899804) (lf 12953526425) (lf 12953526425)) (node (lf 9298167940976811278492) (lf 7305604282303086018568) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16846119099) (lf 8707908159957497610334) (lf 16846119099) (lf 16846119099))) (node (node (lf 51129237069837) (lf 878304193461829676) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341807) (lf 9298023803242437673012) (lf 4228341807) (lf 4228341807)) (node (lf 64328477483077) (lf 7305757406889440149516) (lf 64328477483077) (lf 64328477483077)) (lf 8658067521)) (node (node (lf 3154452519) (lf 125357748936804) (lf 3154452519) (lf 3154452519)) (node (lf 127556839309448) (lf 76973800554508) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449976939) (lf 8560181047596826542106) (lf 7449976939) (lf 7449976939)) (lf 3309867))) (node (node (node (lf 13355786375) (lf 3539321) (lf 13355786375) (lf 13355786375)) (node (lf 483379) (lf 109964048859200) (lf 483379) (lf 483379)) (node (lf 6510272597) (lf 1112519963132674118) (lf 6510272597) (lf 6510272597)) (node (lf 8121131093) (lf 9445777908613570691140) (lf 8121131093) (lf 8121131093))) (node (node (lf 116560313385106) (lf 878294296783290396) (lf 116560313385106) (lf 116560313385106)) (node (lf 1126004372998078618) (lf 1035937875927810076) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862815) (lf 9445579717244617195528) (lf 140202833862815) (lf 140202833862815)) (lf 141304224768189)) (node (node (lf 990895282651873420) (lf 109962840858670) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575929) (lf 1117015866312949856) (lf 4362575929) (lf 4362575929)) (node (lf 134706081079493) (lf 891789697402585100) (lf 134706081079493) (lf 134706081079493)) (lf 141303956119745)) (node (node (lf 1333122668064743432) (lf 1026938375871692886) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 1794243) (lf 846775146571595802) (lf 1794243) (lf 1794243)) (node (lf 68726792429613) (lf 8781650062872800903194) (lf 68726792429613) (lf 68726792429613)) (lf 3408193))) (node (node (node (lf 110512261177481) (lf 85771571781660) (lf 110512261177481) (lf 110512261177481)) (node (lf 2007221) (lf 7084252369413516525592) (lf 2007221) (lf 2007221)) (node (lf 6241869907) (lf 140754065293392) (lf 6241869907) (lf 6241869907)) (node (lf 16443547829) (lf 8707863110767084290118) (lf 16443547829) (lf 16443547829))) (node (node (lf 7895918115861830975622) (lf 1116978478823964700) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723839311901) (lf 6862963501421172195358) (lf 68723839311901) (lf 68723839311901)) (node (lf 70925010329681) (lf 990866690986868744) (lf 70925010329681) (lf 70925010329681)) (lf 9445872513900345000124)) (node (node (lf 6509813789) (lf 1026919680415924276) (lf 6509813789) (lf 6509813789)) (node (lf 1613893) (lf 846775145363636232) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394278) (lf 8781641047976964751372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260681)) (node (node (lf 3959808045) (lf 1135032463510175844) (lf 3959808045) (lf 3959808045)) (node (lf 7449747535) (lf 1112496872717058108) (lf 7449747535) (lf 7449747535)) (node (lf 7449927727) (lf 8560181066288524214332) (lf 7449927727) (lf 7449927727)) (lf 3244363)))) (node (node (node (node (lf 286727) (lf 3244383) (lf 286727) (lf 286727)) (node (lf 15906349229) (lf 1008892088102420508) (lf 15906349229) (lf 15906349229)) (node (lf 6241820755) (lf 107757508788275) (lf 6241820755) (lf 6241820755)) (node (lf 8657936465) (lf 8781695117560772362300) (lf 8657936465) (lf 8657936465))) (node (node (lf 918828892453707914) (lf 125353990381668) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3825639465) (lf 6346436651858344083484) (lf 3825639465) (lf 3825639465)) (node (lf 12839492374438441861148) (lf 6936606350433440595976) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056315) (lf 1071986461069115472) (lf 2056315) (lf 2056315))) (node (node (lf 102815008776339) (lf 954870334661230632) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100905971885) (lf 9297969755648862617644) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 9445804897225986129928) (lf 15504023779) (lf 15504023779)) (lf 9408965512754617893054)) (node (node (lf 12148121763) (lf 954870336271843392) (lf 12148121763) (lf 12148121763)) (node (lf 8486430125394151096454) (lf 806229005090111500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608430249) (lf 9445579727140221845530) (lf 128108608430249) (lf 128108608430249)) (lf 3178785))) (node (node (node (lf 873787397950750854) (lf 3457393) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 12953444497) (lf 1116987275252531244) (lf 12953444497) (lf 12953444497)) (node (lf 6376054855) (lf 1153029268759904324) (lf 6376054855) (lf 6376054855)) (node (lf 2023635) (lf 1153029265336959044) (lf 2023635) (lf 2023635))) (node (node (lf 14161240211) (lf 954870333587488792) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 8264925057125391384604) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 8559982879317617229832) (lf 53332690034775) (lf 53332690034775)) (node (lf 70926889492541) (lf 9445795942803289505896) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 6241624093) (lf 954857688331354156) (lf 6241624093) (lf 6241624093)) (node (lf 12953575611) (lf 9150593969139103825978) (lf 12953575611) (lf 12953575611)) (node (lf 13134568226422340206660) (lf 8560136003903971360780) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 70926620958785)) (node (node (lf 11342766215) (lf 136352865214584) (lf 11342766215) (lf 11342766215)) (node (lf 876611) (lf 999897532962947084) (lf 876611) (lf 876611)) (node (lf 16040960235) (lf 990876586591518746) (lf 16040960235) (lf 16040960235)) (lf 3473717))) (node (node (node (lf 1122313) (lf 3416479) (lf 1122313) (lf 1122313)) (node (lf 1532083) (lf 123158725263456) (lf 1532083) (lf 1532083)) (node (lf 6510272537) (lf 135804450734160) (lf 6510272537) (lf 6510272537)) (node (lf 8389566517) (lf 990900775847329862) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910035) (lf 837755301926486044) (lf 1677910035) (lf 1677910035)) (node (lf 35738222026781) (lf 8265105201110486532124) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161194654) (lf 8191237149027105013768) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224719085)) (node (node (lf 253975) (lf 1026916381881040942) (lf 253975) (lf 253975)) (node (lf 17248559295) (lf 8265105231896812109908) (lf 17248559295) (lf 17248559295)) (node (lf 9003074085041039229124) (lf 8707754992490189996044) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 1157564758855778496)) (node (node (lf 11342766217) (lf 1144031966183538774) (lf 11342766217) (lf 11342766217)) (node (lf 1925259) (lf 98416626106394) (lf 1925259) (lf 1925259)) (node (lf 139104127590573) (lf 9445795899922336022554) (lf 139104127590573) (lf 139104127590573)) (lf 3178821))) (node (node (node (lf 900812294115631238) (lf 107212988088350) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 93696104730989123072213014) (lf 8265006119719660945432) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967087323) (lf 1112518865097424988) (lf 14967087323) (lf 14967087323)) (node (lf 974951) (lf 8781695123058330501190) (lf 974951) (lf 974951))) (node (node (lf 3825410057) (lf 1144021518205829148) (lf 3825410057) (lf 3825410057)) (node (lf 68723570745373) (lf 900814494748737576) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838173) (lf 1071931485487497224) (lf 8657838173) (lf 8657838173)) (lf 2089087)) (node (node (lf 4362313753) (lf 1135014320561684532) (lf 4362313753) (lf 4362313753)) (node (lf 11953940565910645915652) (lf 882780301741817864) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1908841) (lf 8781650055176219508748) (lf 1908841) (lf 1908841)) (lf 3244301)) (node (node (lf 1342130966160048162) (lf 1135033563021803622) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 647239) (lf 1112510066856788028) (lf 647239) (lf 647239)) (node (lf 69826438291503) (lf 990895278289190972) (lf 69826438291503) (lf 69826438291503)) (lf 3178833)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 385063) (lf 783713206245113886) (lf 385063) (lf 385063)) (node (lf 7852433477) (lf 990899682174271556) (lf 7852433477) (lf 7852433477)) (node (lf 1007733) (lf 9445804925813288452156) (lf 1007733) (lf 1007733))) (node (node (lf 148439304617990) (lf 136349106659448) (lf 148439304617990) (lf 148439304617990)) (node (lf 4362543129) (lf 9150341751067296202780) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 8117197971152999383048) (lf 139103322218709) (lf 139103322218709)) (node (lf 17114833147) (lf 8707863122861712195676) (lf 17114833147) (lf 17114833147))) (node (node (lf 8043618172539944263818) (lf 1026927928699289640) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808194401697964) (lf 900825490133614636) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15504007331) (lf 693631313797922828) (lf 15504007331) (lf 15504007331)) (lf 8658083961)) (node (node (lf 15369347241) (lf 1026927930309902400) (lf 15369347241) (lf 15369347241)) (node (lf 110514274869385) (lf 882803942651101196) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835670185) (lf 8191237158922709663770) (lf 136904835670185) (lf 136904835670185)) (lf 3326241))) (node (node (node (lf 1105927) (lf 3424627) (lf 1105927) (lf 1105927)) (node (lf 12953395345) (lf 109963243552820) (lf 12953395345) (lf 12953395345)) (node (lf 122609976631447) (lf 990900781685899334) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 8781641078763290329156) (lf 2056371) (lf 2056371))) (node (node (lf 12147990675) (lf 1026927927625547800) (lf 12147990675) (lf 12147990675)) (node (lf 94905178124558541550665754) (lf 7084387479601361141788) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825498701855) (lf 7231970428395444469768) (lf 69825498701855) (lf 69825498701855)) (lf 68726792364093)) (node (node (lf 14832345243) (lf 1026927928967725100) (lf 14832345243) (lf 14832345243)) (node (lf 12819325103) (lf 9371954901322555981888) (lf 12819325103) (lf 12819325103)) (node (lf 130307497681093) (lf 7305793435686459179020) (lf 130307497681093) (lf 130307497681093)) (lf 141304359002337)) (node (node (lf 11745419399) (lf 1008922877850550356) (lf 11745419399) (lf 11745419399)) (node (lf 1679555) (lf 1062947927746248716) (lf 1679555) (lf 1679555)) (node (lf 16846282987) (lf 1071941381092147226) (lf 16846282987) (lf 16846282987)) (lf 3424567))) (node (node (node (lf 1188972293469052934) (lf 3383707) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 11363716799950966136882) (lf 138551888052348) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8120868889) (lf 129749620490291) (lf 8120868889) (lf 8120868889)) (node (lf 16980582645) (lf 1071965570347958342) (lf 16980582645) (lf 16980582645))) (node (node (lf 10671562903) (lf 109964250284060) (lf 10671562903) (lf 10671562903)) (node (lf 68723570860085) (lf 9298167905236374257692) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 9445615746041636225032) (lf 1843297) (lf 1843297)) (lf 141304224653501)) (node (node (lf 122606218076311) (lf 1135014320159031342) (lf 122606218076311) (lf 122606218076311)) (node (lf 1153027620231151800) (lf 9298276029010826690656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 131407277777123) (lf 999876089399083020) (lf 131407277777123) (lf 131407277777123)) (lf 3227907)) (node (node (lf 1908905) (lf 1117015865977405536) (lf 1908905) (lf 1908905)) (node (lf 13758931085) (lf 999897533902471194) (lf 13758931085) (lf 13758931085)) (node (lf 1067481769849749676) (lf 8191237177614407335996) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3293509))) (node (node (node (lf 1269899) (lf 107214061830190) (lf 1269899) (lf 1269899)) (node (lf 1515671) (lf 1135017067461705752) (lf 1515671) (lf 1515671)) (node (lf 14967070931) (lf 1062971569863491678) (lf 14967070931) (lf 14967070931)) (node (lf 2023655) (lf 999920069864292432) (lf 2023655) (lf 2023655))) (node (node (lf 12416393353) (lf 878304192522305566) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187757) (lf 900825489865179176) (lf 106115557187757) (lf 106115557187757)) (node (lf 8657838173) (lf 8707854069482969071624) (lf 8657838173) (lf 8657838173)) (lf 115457138711704186634616894)) (node (node (lf 1297071879068287000) (lf 954865384912748602) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1026932878649893058) (lf 1112497968739041288) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8121032807) (lf 9445777877827245113356) (lf 8121032807) (lf 8121032807)) (lf 3162383)) (node (node (lf 1417261) (lf 1144052856904466556) (lf 1417261) (lf 1417261)) (node (lf 14966972615) (lf 1044938475629772860) (lf 14966972615) (lf 14966972615)) (node (lf 1076488969238724782) (lf 1071960072789819452) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 3342673)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 16040452263) (lf 1008893187614048286) (lf 16040452263) (lf 16040452263)) (node (lf 14295916741) (lf 1044942877702815812) (lf 14295916741) (lf 14295916741)) (node (lf 111830139851395718072385586) (lf 8707755023276515573828) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731932296) (lf 139651064135806) (lf 9731932296) (lf 9731932296)) (node (lf 8120639513) (lf 7084324429206577840156) (lf 8120639513) (lf 8120639513)) (node (lf 139103053717661) (lf 8781280757807751200776) (lf 139103053717661) (lf 139103053717661)) (node (lf 17114816747) (lf 8781695135152958406748) (lf 17114816747) (lf 17114816747))) (node (node (lf 1946378253) (lf 1144021519011135528) (lf 1946378253) (lf 1946378253)) (node (lf 4362592315) (lf 9150593961442522431532) (lf 4362592315) (lf 4362592315)) (node (lf 57731139264581) (lf 8707556834106585333772) (lf 57731139264581) (lf 57731139264581)) (lf 70927023611969)) (node (node (lf 125355869667490) (lf 1144021520621748288) (lf 125355869667490) (lf 125355869667490)) (node (lf 110514207752328) (lf 891789700019830796) (lf 110514207752328) (lf 110514207752328)) (node (lf 9150634525732254580904) (lf 9445615755937240875034) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457321))) (node (node (node (lf 319495) (lf 3408249) (lf 319495) (lf 319495)) (node (lf 105564794618000) (lf 109963646206010) (lf 105564794618000) (lf 105564794618000)) (node (lf 1108007568553951382) (lf 1112516664597741638) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9224480056518695862450) (lf 8781650085962545086532) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295670937) (lf 1144021517937393688) (lf 14295670937) (lf 14295670937)) (node (lf 855787295844221082) (lf 9297996768450533867548) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664121374) (lf 8191201120230085984264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 114852675792889672121417788)) (node (node (lf 12684861581) (lf 1135014320024813612) (lf 12684861581) (lf 12684861581)) (node (lf 17114325167) (lf 1035944475950366804) (lf 17114325167) (lf 17114325167)) (node (lf 15906709733) (lf 8560172032700990390284) (lf 15906709733) (lf 15906709733)) (lf 141304358772929)) (node (node (lf 1384489) (lf 1117009268907638868) (lf 1384489) (lf 1384489)) (node (lf 1695939) (lf 1112519959240359948) (lf 1695939) (lf 1695939)) (node (lf 68726792478821) (lf 8707854079378573721626) (lf 68726792478821) (lf 68726792478821)) (lf 3195197))) (node (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (node (lf 1515701) (lf 1144037460319125600) (lf 1515701) (lf 1515701)) (node (lf 1549304248956272664) (lf 130849266335795) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 16980549861) (lf 8707854103567829532742) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429642899) (lf 963877533110681628) (lf 14429642899) (lf 14429642899)) (node (lf 35738221977629) (lf 9150620974244193681436) (lf 35738221977629) (lf 35738221977629)) (node (lf 6510338141) (lf 8560181037701221892104) (lf 6510338141) (lf 6510338141)) (lf 139104664395965)) (node (node (lf 122058542669978) (lf 878307492533633076) (lf 122058542669978) (lf 122058542669978)) (node (lf 1614019) (lf 806221308240166920) (lf 1614019) (lf 1614019)) (node (lf 128108608413863) (lf 1152998479011381260) (lf 128108608413863) (lf 128108608413863)) (lf 3383707)) (node (node (lf 12416524425) (lf 1035953271707844708) (lf 12416524425) (lf 12416524425)) (node (lf 1062970472097415308) (lf 1112518860668239898) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1957999) (lf 9445615774628938547260) (lf 1957999) (lf 1957999)) (lf 3227975))) (node (node (node (lf 147337511018500) (lf 107215269789760) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466519) (lf 8265105198911463276568) (lf 1466519) (lf 1466519)) (node (lf 16846119067) (lf 1062977063395098728) (lf 16846119067) (lf 16846119067)) (node (lf 113643749955258445950943288) (lf 1153042459476590672) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 50029859676187) (lf 1144001176099864606) (lf 50029859676187) (lf 50029859676187)) (node (lf 139100906021045) (lf 1035937876733116456) (lf 139100906021045) (lf 139100906021045)) (node (lf 8657838161) (lf 8707863076682223829000) (lf 8657838161) (lf 8657838161)) (lf 141304358887647)) (node (node (lf 1297089473536032792) (lf 1026927929907249210) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 12027736550504854511682) (lf 135798813491208) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7047258153) (lf 7231970438291049119770) (lf 7047258153) (lf 7047258153)) (lf 3293455)) (node (node (lf 59927477723149) (lf 1116976280136253464) (lf 59927477723149) (lf 59927477723149)) (node (lf 5839167571) (lf 1062952874139287612) (lf 5839167571) (lf 5839167571)) (node (lf 7449976937) (lf 8707854098070271393852) (lf 7449976937) (lf 7449976937)) (lf 3178845))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 286725) (lf 286725)) (node (lf 15906349229) (lf 109961632940060) (lf 15906349229) (lf 15906349229)) (node (lf 14698569875) (lf 1153057306910392380) (lf 14698569875) (lf 14698569875)) (node (lf 8657952849) (lf 8781650081564498575420) (lf 8657952849) (lf 8657952849))) (node (node (lf 774704907479523466) (lf 123154967126112) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 2023575) (lf 8264852999531353325596) (lf 2023575) (lf 2023575)) (node (lf 68725718556701) (lf 1153052355081388083) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315284664) (lf 1062977062656868432) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426501156891) (lf 878307491728326696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 106115557073053) (lf 6862999537914772619308) (lf 106115557073053) (lf 106115557073053)) (node (lf 17181712606) (lf 9445777875628221857800) (lf 17181712606) (lf 17181712606)) (lf 9445881521099734106302)) (node (node (lf 1859747) (lf 1144016569262653498) (lf 1859747) (lf 1859747)) (node (lf 127007083520135) (lf 1112518859460280328) (lf 127007083520135) (lf 127007083520135)) (node (lf 128108608659625) (lf 8560136011600552755226) (lf 128108608659625) (lf 128108608659625)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3285391) (lf 1335443) (lf 1335443)) (node (lf 11745468561) (lf 1116985076229275688) (lf 11745468561) (lf 11745468561)) (node (lf 1098999269653364932) (lf 1071964470836232243) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007219) (lf 1044942872669454404) (lf 2007219) (lf 2007219))) (node (node (lf 1728659) (lf 878300893584719896) (lf 1728659) (lf 1728659)) (node (lf 16711688377) (lf 9150359765465805717532) (lf 16711688377) (lf 16711688377)) (node (lf 9298154428528259072156) (lf 693629114774667272) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9372081034554964132026) (lf 8781695136252470034526) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 51131384569883) (lf 878307491996762156) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228243487) (lf 1035937877538422836) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918533) (lf 846753701128798220) (lf 64328745918533) (lf 64328745918533)) (lf 70926889394241)) (node (node (lf 6912548903) (lf 126457260105830) (lf 6912548903) (lf 6912548903)) (node (lf 745551) (lf 135799081926668) (lf 745551) (lf 745551)) (node (lf 8255283307) (lf 8707755000186771390490) (lf 8255283307) (lf 8255283307)) (lf 3326251))) (node (node (node (lf 13355901063) (lf 3187075) (lf 13355901063) (lf 13355901063)) (node (lf 417827) (lf 1008911879311720512) (lf 417827) (lf 417827)) (node (lf 8120885333) (lf 1153030368271532102) (lf 8120885333) (lf 8120885333)) (node (lf 8121131061) (lf 8781713136357328388164) (lf 8121131061) (lf 8121131061))) (node (node (lf 116560313417874) (lf 774704907143184412) (lf 116560313417874) (lf 116560313417874)) (node (lf 1548349) (lf 1117002669220626460) (lf 1548349) (lf 1548349)) (node (lf 140202699579551) (lf 7305793433487435923464) (lf 140202699579551) (lf 140202699579551)) (lf 139105067180253)) (node (node (lf 1302559) (lf 109964250431534) (lf 1302559) (lf 1302559)) (node (lf 8657575997) (lf 1035953272043389028) (lf 8657575997) (lf 8657575997)) (node (lf 16443613413) (lf 8117459182130410602508) (lf 16443613413) (lf 16443613413)) (lf 1157564759124410592)) (node (node (lf 1384615) (lf 1035945575126450262) (lf 1384615) (lf 1384615)) (node (lf 1925315) (lf 882803943590625306) (lf 1925315) (lf 1925315)) (node (lf 13429788191944845590572) (lf 8707908122574102265882) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3440961))) (node (node (node (lf 110512261243017) (lf 107212853870620) (lf 110512261243017) (lf 110512261243017)) (node (lf 466983) (lf 900805697581842456) (lf 466983) (lf 466983)) (node (lf 8255152219) (lf 999920075568562268) (lf 8255152219) (lf 8255152219)) (node (lf 16443416757) (lf 8781650087062056714310) (lf 16443416757) (lf 16443416757))) (node (node (lf 1253401) (lf 1116999920441557020) (lf 1253401) (lf 1253401)) (node (lf 33538661785629) (lf 900822190659158046) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510338129) (lf 999873890375827464) (lf 6510338129) (lf 6510338129)) (lf 9445872513899808129212)) (node (node (lf 4362330137) (lf 1026927929504596020) (lf 4362330137) (lf 4362330137)) (node (lf 1459221260487139394) (lf 1112492471180820488) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9076843046387410583718) (lf 9445723834631716569100) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326217)) (node (node (lf 7181033517) (lf 1144039659006836836) (lf 7181033517) (lf 7181033517)) (node (lf 663631) (lf 103366106153020) (lf 663631) (lf 663631)) (node (lf 8523735119) (lf 8707755018878469062716) (lf 8523735119) (lf 8523735119)) (lf 3260747)))) (node (node (node (node (lf 548871) (lf 3277151) (lf 548871) (lf 548871)) (node (lf 15906218125) (lf 1116978479159509020) (lf 15906218125) (lf 15906218125)) (node (lf 5704933445) (lf 107764152664132) (lf 5704933445) (lf 5704933445)) (node (lf 8657903697) (lf 9445777904215524180028) (lf 8657903697) (lf 8657903697))) (node (node (lf 3154370567) (lf 125357412974692) (lf 3154370567) (lf 3154370567)) (node (lf 3825639449) (lf 900812294920142876) (lf 3825639449) (lf 3825639449)) (node (lf 12839492372788973043740) (lf 7231754255613330292744) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8523849851) (lf 1153051255569743952) (lf 8523849851) (lf 8523849851))) (node (node (lf 120409073901723) (lf 963877533915988008) (lf 120409073901723) (lf 120409073901723)) (node (lf 139100905971869) (lf 7084387488397454164012) (lf 139100905971869) (lf 139100905971869)) (node (lf 15772459235) (lf 6936669403027247153164) (lf 15772459235) (lf 15772459235)) (lf 2105473)) (node (node (lf 15369347235) (lf 963877535526600768) (lf 15369347235) (lf 15369347235)) (node (lf 8486466154191170060422) (lf 1112473779751305228) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 7305793443383040573466) (lf 136904835899593) (lf 136904835899593)) (lf 3211553))) (node (node (node (lf 872488965) (lf 3482023) (lf 872488965) (lf 872488965)) (node (lf 12953428137) (lf 1116988374764159022) (lf 12953428137) (lf 12953428137)) (node (lf 5839052823) (lf 1153057307447263300) (lf 5839052823) (lf 5839052823)) (node (lf 2023603) (lf 8191345268403510935620) (lf 2023603) (lf 2023603))) (node (node (lf 10537345171) (lf 963877532842246168) (lf 10537345171) (lf 10537345171)) (node (lf 9150449853405299277976) (lf 6862999529118679597084) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690034719) (lf 8707556831907562078216) (lf 53332690034719) (lf 53332690034719)) (node (lf 70926889361469) (lf 9445804952201567518828) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51131384569869) (lf 954870334929666092) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575599) (lf 1008916280579457088) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418583777348) (lf 8707709956493916209164) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 8657838145)) (node (node (lf 15503532199) (lf 138551888470140) (lf 15503532199) (lf 15503532199)) (node (lf 876635) (lf 1112511163147206668) (lf 876635) (lf 876635)) (node (lf 15906726115) (lf 999883785980477466) (lf 15906726115) (lf 15906726115)) (lf 3522869))) (node (node (node (lf 9740061028098481635332) (lf 3441021) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1466531) (lf 125357748519012) (lf 1466531) (lf 1466531)) (node (lf 8120885273) (lf 135804584968272) (lf 8120885273) (lf 8120885273)) (node (lf 7852564565) (lf 999907975236288582) (lf 7852564565) (lf 7852564565))) (node (node (lf 2080579607) (lf 864776899690758172) (lf 2080579607) (lf 2080579607)) (node (lf 68723839311931) (lf 9150548916650155622428) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918371161129118) (lf 8560172030501967134728) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224719069)) (node (node (lf 516127) (lf 1035935128356700206) (lf 516127) (lf 516127)) (node (lf 12953559225) (lf 9150548947436481200212) (lf 12953559225) (lf 12953559225)) (node (lf 1892455) (lf 8781541968785162420236) (lf 1892455) (lf 1892455)) (lf 1157563659344150720)) (node (node (lf 15637749927) (lf 1026943869671735392) (lf 15637749927) (lf 15637749927)) (node (lf 8634058124478226382986) (lf 135800021450778) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 130307497500845) (lf 7305793462074738245692) (lf 130307497500845) (lf 130307497500845)) (lf 3195205))) (node (node (node (lf 900812294652502150) (lf 107213659177000) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1515699) (lf 963880281621315608) (lf 1515699) (lf 1515699)) (node (lf 14832853203) (lf 1071977664975962163) (lf 14832853203) (lf 14832853203)) (node (lf 974935) (lf 9445777909713082318918) (lf 974935) (lf 974935))) (node (node (lf 204809) (lf 878294296917508126) (lf 204809) (lf 204809)) (node (lf 95509714830349899919622172) (lf 8264916056523206393896) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 794717) (lf 1152996279988125704) (lf 794717) (lf 794717)) (lf 70927023726687)) (node (node (lf 6509797401) (lf 1144021519816441908) (lf 6509797401) (lf 6509797401)) (node (lf 125907840344261) (lf 1112496869227397128) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047274597) (lf 9445732841830971326476) (lf 7047274597) (lf 7047274597)) (lf 3260685)) (node (node (lf 1342130966965370924) (lf 1144040762276560998) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449862223) (lf 999902483382517820) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 999902477678149692) (lf 140203773452463) (lf 140203773452463)) (lf 3211601)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424613) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 516143) (lf 810734804009386014) (lf 516143) (lf 516143)) (node (lf 64327672045637) (lf 1112510067393658948) (lf 64327672045637) (lf 64327672045637)) (node (lf 958563) (lf 891820483728162884) (lf 958563) (lf 958563))) (node (node (lf 148439304618014) (lf 136352529252472) (lf 148439304618014) (lf 148439304618014)) (node (lf 8120705081) (lf 9297915703657241051164) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 8190984947447971807240) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980599019) (lf 8781650099156684619868) (lf 16980599019) (lf 16980599019))) (node (node (lf 8043618171440365453450) (lf 1035935127954047016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401632412) (lf 9298023798844391161900) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8634112179769926238370) (lf 8117261023746805940236) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023808577)) (node (node (lf 15369412777) (lf 1035935129564659776) (lf 15369412777) (lf 15369412777)) (node (lf 128106595147913) (lf 1112496869495832588) (lf 128106595147913) (lf 128106595147913)) (node (lf 1117020816129425608) (lf 8560172040397571784730) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375401))) (node (node (node (lf 73735) (lf 3539315) (lf 73735) (lf 73735)) (node (lf 864786797510852752) (lf 1008905282241953844) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 118211661586583) (lf 1112510067527876678) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 9445723865418042146884) (lf 1859795) (lf 1859795))) (node (node (lf 14295670931) (lf 1035935126880305176) (lf 14295670931) (lf 14295670931)) (node (lf 105016045559963) (lf 900822190524940316) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909938719) (lf 7305757404690416893960) (lf 52232909938719) (lf 52232909938719)) (lf 114852675792889672658419804)) (node (node (lf 103914386186381) (lf 1035935128222482476) (lf 103914386186381) (lf 103914386186381)) (node (lf 12819325087) (lf 9371972915721065496640) (lf 12819325087) (lf 12819325087)) (node (lf 15906676963) (lf 882782498147827724) (lf 15906676963) (lf 15906676963)) (lf 141304359002305)) (node (node (lf 15503581351) (lf 1026937272601968724) (lf 15503581351) (lf 15503581351)) (node (lf 1794253) (lf 1062926485860220940) (lf 1794253) (lf 1794253)) (node (lf 1126030764565946594) (lf 1153006175592775706) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3522871))) (node (node (node (lf 1188972293469052932) (lf 3408255) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1387172460663054386) (lf 1008922874427998292) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8120967193) (lf 129754385449040) (lf 8120967193) (lf 8120967193)) (node (lf 16712114405) (lf 1153030364848586822) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893319) (lf 954848892238331932) (lf 10268893319) (lf 10268893319)) (node (lf 33539064438813) (lf 9371954881531346681884) (lf 33539064438813) (lf 33539064438813)) (node (lf 6510338141) (lf 891787498379329544) (lf 6510338141) (lf 6510338141)) (lf 141304224522429)) (node (node (lf 122608365592731) (lf 1144009972192886830) (lf 122608365592731) (lf 122608365592731)) (node (lf 1597507) (lf 9372063005305799114848) (lf 1597507) (lf 1597507)) (node (lf 128108608643271) (lf 1044912086343876620) (lf 128108608643271) (lf 128108608643271)) (lf 3252619)) (node (node (lf 12416524425) (lf 1135030264486920288) (lf 12416524425) (lf 12416524425)) (node (lf 15906611405) (lf 1044933530176258074) (lf 15906611405) (lf 15906611405)) (node (lf 1135037413930401964) (lf 8560172059089269456956) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3342661))) (node (node (node (lf 1155085) (lf 107214464483380) (lf 1155085) (lf 1155085)) (node (lf 2023609) (lf 7896161310237346398232) (lf 2023609) (lf 2023609)) (node (lf 16846151899) (lf 1112518865231642718) (lf 16846151899) (lf 16846151899)) (node (lf 2023639) (lf 1044956066809086032) (lf 2023639) (lf 2023639))) (node (node (lf 101165338640520) (lf 1008893187278503966) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557187741) (lf 9371810772940340330536) (lf 106115557187741) (lf 106115557187741)) (node (lf 8657838161) (lf 8781641045777941495816) (lf 8657838161) (lf 8657838161)) (lf 115457138711701987074490430)) (node (node (lf 1297089471254331416) (lf 963877535123947578) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1026937276696404162) (lf 74772159815688) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7047274537) (lf 8781713105571002810380) (lf 7047274537) (lf 7047274537)) (lf 3211535)) (node (node (lf 4094009357) (lf 711652313672171544) (lf 4094009357) (lf 4094009357)) (node (lf 16040714439) (lf 1112516663926652988) (lf 16040714439) (lf 16040714439)) (node (lf 1144045712696787118) (lf 1153024867290447932) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3424615) (lf 1597575) (lf 1597575)) (node (lf 16040583343) (lf 1134993977180651550) (lf 16040583343) (lf 16040583343)) (node (lf 134705007206597) (lf 1112516664463523908) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023669) (lf 8781541999571487998020) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 702645114081869848) (lf 1204243) (lf 1204243)) (node (lf 12953526453) (lf 900814493943431196) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811344076) (lf 9445363544462503018504) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114816731) (lf 9445777921807710224476) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093878299) (lf 878297596391964716) (lf 4093878299) (lf 4093878299)) (node (lf 4362592303) (lf 9371954891426951331886) (lf 4362592303) (lf 4362592303)) (node (lf 59930162520133) (lf 8781343810401557757964) (lf 59930162520133) (lf 59930162520133)) (lf 8658067577)) (node (node (lf 125356406538402) (lf 116561655914580) (lf 125356406538402) (lf 125356406538402)) (node (lf 1044945627757707400) (lf 1112497969007476748) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020816129196200) (lf 891797393983979546) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3522857))) (node (node (node (lf 581639) (lf 3424633) (lf 581639) (lf 581639)) (node (lf 105564794585232) (lf 1008908580776837178) (lf 105564794585232) (lf 105564794585232)) (node (lf 1108003719927611542) (lf 1062958375723958342) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2007157) (lf 9445732872617296904260) (lf 2007157) (lf 2007157))) (node (node (lf 14295670941) (lf 711654512359882780) (lf 14295670941) (lf 14295670941)) (node (lf 1126004373065261234) (lf 8265006121918684200988) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202833862871) (lf 8560136001704948105224) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792886373586534460)) (node (node (lf 14832345229) (lf 1144008872681259052) (lf 14832345229) (lf 14832345229)) (node (lf 17114325151) (lf 1008923977697722454) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644037) (lf 8707745985290935238668) (lf 134705812644037) (lf 134705812644037)) (lf 141304224751841)) (node (node (lf 1333122668064743462) (lf 1135023667417153620) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 1794255) (lf 1153019920293822476) (lf 1794255) (lf 1794255)) (node (lf 8389501029) (lf 8781641055673546145818) (lf 8389501029) (lf 8389501029)) (lf 3309885))) (node (node (node (lf 110511187370119) (lf 3178881) (lf 110511187370119) (lf 110511187370119)) (node (lf 16443187381) (lf 1117019161089736806) (lf 16443187381) (lf 16443187381)) (node (lf 1549304248956256280) (lf 130853897093200) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 16980549845) (lf 8781641079862801956934) (lf 16980549845) (lf 16980549845))) (node (node (lf 10671546503) (lf 1008892087766876188) (lf 10671546503) (lf 10671546503)) (node (lf 68723839311925) (lf 9298275991627431346204) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 8707754990291166740488) (lf 6510338129) (lf 6510338129)) (lf 139104127525053)) (node (node (lf 122058542669974) (lf 109964250480692) (lf 122058542669974) (lf 122058542669974)) (node (lf 1630403) (lf 1112466082901360648) (lf 1630403) (lf 1630403)) (node (lf 131407143526599) (lf 8191345237617185357836) (lf 131407143526599) (lf 131407143526599)) (lf 3178761)) (node (node (lf 15637881001) (lf 1117018061242564708) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 1071941381091909658) (lf 1695823) (lf 1695823)) (node (lf 8523735147) (lf 891816085681651772) (lf 8523735147) (lf 8523735147)) (lf 3342663))) (node (node (node (lf 147337511141389) (lf 13422952587) (lf 147337511141389) (lf 147337511141389)) (node (lf 1564839) (lf 9150548914451132366872) (lf 1564839) (lf 1564839)) (node (lf 1810525) (lf 1071984262045827123) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 1044957166320730192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 50031738724379) (lf 878296496611885096) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100906021037) (lf 1117002670025932840) (lf 139100906021037) (lf 139100906021037)) (node (lf 141302345490653) (lf 8781650052977196253192) (lf 141302345490653) (lf 141302345490653)) (lf 141304358887615)) (node (node (lf 1335331) (lf 1035935129162006586) (lf 1335331) (lf 1335331)) (node (lf 12027664488512300269574) (lf 990890333439754248) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 66527500738601) (lf 7305757414586021543962) (lf 66527500738601) (lf 66527500738601)) (lf 3326223)) (node (node (lf 1548461) (lf 711654512695427100) (lf 1548461) (lf 1548461)) (node (lf 14430150867) (lf 1112518862949941308) (lf 14430150867) (lf 14430150867)) (node (lf 8657952877) (lf 8781641074365243818044) (lf 8657952877) (lf 8657952877)) (lf 3195229))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 548869) (lf 548869)) (node (lf 15906218125) (lf 954848892573876252) (lf 15906218125) (lf 15906218125)) (node (lf 8043744303020015894674) (lf 891820490371940420) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8657936489) (lf 9445732868219250393148) (lf 8657936489) (lf 8657936489))) (node (node (lf 918820095555379338) (lf 123154966773827) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 9076653869361316282518) (lf 9297870667660967264284) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 1153057310265835630) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1121531563521933496) (lf 1071984262045827152) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10404369013426366930962) (lf 109962438205480) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139101174472877) (lf 7084360466799689891884) (lf 139101174472877) (lf 139101174472877)) (node (lf 17181712604) (lf 8781713103371979554824) (lf 17181712604) (lf 17181712604)) (lf 9445881521099733975230)) (node (node (lf 12148088995) (lf 1144021520219095098) (lf 12148088995) (lf 12148088995)) (node (lf 8486466157489772093634) (lf 1071931485487259656) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136904835915977) (lf 8707709964190497603610) (lf 136904835915977) (lf 136904835915977)) (lf 3293467))) (node (node (node (lf 1597587) (lf 3375473) (lf 1597587) (lf 1597587)) (node (lf 12953444521) (lf 109962706681900) (lf 12953444521) (lf 12953444521)) (node (lf 1761367) (lf 1071964475467087940) (lf 1761367) (lf 1761367)) (node (lf 2056439) (lf 1062957271447371844) (lf 2056439) (lf 2056439))) (node (node (lf 10403111059) (lf 878307490654584856) (lf 10403111059) (lf 10403111059)) (node (lf 12416524441) (lf 9297933718055750565916) (lf 12416524441) (lf 12416524441)) (node (lf 9298167940976408625308) (lf 8117261021547782684680) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2072701) (lf 8781713150650979549278) (lf 2072701) (lf 2072701))) (node (node (lf 4093878285) (lf 109962706640940) (lf 4093878285) (lf 4093878285)) (node (lf 8523341871) (lf 9298023806540972556346) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076773038304280644) (lf 8117414146134136815628) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 8658034785)) (node (node (lf 6912598055) (lf 126457260564582) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 990890333708189708) (lf 876623) (lf 876623)) (node (lf 893035) (lf 8781541976481743814682) (lf 893035) (lf 893035)) (lf 3391797))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 417811) (lf 1116998270368809024) (lf 417811) (lf 417811)) (node (lf 5839167513) (lf 1153057307581481030) (lf 5839167513) (lf 5839167513)) (node (lf 8389566565) (lf 9445795923012080205892) (lf 8389566565) (lf 8389566565))) (node (node (lf 116560313417880) (lf 810733699330375708) (lf 116560313417880) (lf 116560313417880)) (node (lf 35738222026805) (lf 1135017067730141212) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918371161194702) (lf 882780299124572168) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139105067180221)) (node (node (lf 253979) (lf 954870335063883822) (lf 253979) (lf 253979)) (node (lf 11806492703664705601592) (lf 1117018065336205412) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15906676933) (lf 8191246158425383026700) (lf 15906676933) (lf 15906676933)) (lf 1157564759124410560)) (node (node (lf 11342766217) (lf 1117010368419266646) (lf 11342766217) (lf 11342766217)) (node (lf 1925339) (lf 1112496870435356698) (lf 1925339) (lf 1925339)) (node (lf 139104127639781) (lf 8781695098869074690074) (lf 139104127639781) (lf 139104127639781)) (lf 3522881))) (node (node (node (lf 756688309946753158) (lf 86871083409438) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 417831) (lf 8264843990133075312664) (lf 417831) (lf 417831)) (node (lf 6241869851) (lf 1112516666074136668) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 9445732873716808532038) (lf 991351) (lf 991351))) (node (node (lf 204823) (lf 1134992877333479452) (lf 204823) (lf 204823)) (node (lf 68723570810925) (lf 1008916278297755678) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838175) (lf 1044909887320621064) (lf 8657838175) (lf 8657838175)) (lf 9335178535360133824700)) (node (node (lf 6509813785) (lf 1035935128759353396) (lf 6509813785) (lf 6509813785)) (node (lf 1459212463387459588) (lf 882780298319126536) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 9076870068535266164902) (lf 8560289126291302236172) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178765)) (node (node (lf 7181131821) (lf 1144039662764933220) (lf 7181131821) (lf 7181131821)) (node (lf 6375989319) (lf 135802303152188) (lf 6375989319) (lf 6375989319)) (node (lf 8523735087) (lf 8781541995173441486908) (lf 8523735087) (lf 8523735087)) (lf 3293515)))) (node (node (node (node (lf 286739) (lf 3318163) (lf 286739) (lf 286739)) (node (lf 130304812884109) (lf 1134992877669023772) (lf 130304812884109) (lf 130304812884109)) (node (lf 6241820741) (lf 107760126132292) (lf 6241820741) (lf 6241820741)) (node (lf 1657395038999380072) (lf 8781713131959281877052) (lf 1657395038999380072) (lf 1657395038999380072))) (node (node (lf 148437157003270) (lf 126453502009446) (lf 148437157003270) (lf 148437157003270)) (node (lf 8120639541) (lf 8412471988117571960860) (lf 8120639541) (lf 8120639541)) (node (lf 12839492374438441811996) (lf 7305541231908302716936) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389615675) (lf 1153052355081388112) (lf 8389615675) (lf 8389615675))) (node (node (lf 6862900449933387776138) (lf 1008913530189774888) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 139100905906333) (lf 900822191598682156) (lf 139100905906333) (lf 139100905906333)) (node (lf 15369789603) (lf 7231817308207136849932) (lf 15369789603) (lf 15369789603)) (lf 70927023841401)) (node (node (lf 15369412771) (lf 1008913531800387648) (lf 15369412771) (lf 15369412771)) (node (lf 8486466157489704943750) (lf 846775145632071692) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835899561) (lf 882790194729222170) (lf 136904835899561) (lf 136904835899561)) (lf 3244321))) (node (node (node (lf 4630585349) (lf 3359091) (lf 4630585349) (lf 4630585349)) (node (lf 11611218065) (lf 837768496401563700) (lf 11611218065) (lf 11611218065)) (node (lf 103367511432038389123694614) (lf 108863664291910) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056419) (lf 8560280149878373056580) (lf 2056419) (lf 2056419))) (node (node (lf 12147957907) (lf 1008913529116033048) (lf 12147957907) (lf 12147957907)) (node (lf 1531963) (lf 7084360458003596869660) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 8781343808202534502408) (lf 69825498701911) (lf 69825498701911)) (lf 68727329366109)) (node (node (lf 10537361549) (lf 1008913530458210348) (lf 10537361549) (lf 10537361549)) (node (lf 12953575583) (lf 9150593972437638709312) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425541) (lf 8781496932788888633356) (lf 128108474425541) (lf 128108474425541)) (lf 116061638510497148659564608)) (node (node (lf 11745419427) (lf 139651400097918) (lf 11745419427) (lf 11745419427)) (node (lf 1486246157188972610) (lf 1112516660705427468) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 16846266603) (lf 1044919782925271066) (lf 16846266603) (lf 16846266603)) (lf 3359031))) (node (node (node (lf 1188963496369373188) (lf 3539325) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1466515) (lf 126457260146790) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 127555362160720) (lf 8120967253) (lf 8120967253)) (node (lf 7852564533) (lf 1044943972181082182) (lf 7852564533) (lf 7852564533))) (node (node (lf 5838725143) (lf 878307490923020316) (lf 5838725143) (lf 5838725143)) (node (lf 33539064504365) (lf 9371909845535072895004) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371954918370892693662) (lf 8707745983091911983112) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224719037)) (node (node (lf 778271) (lf 1116988374428614702) (lf 778271) (lf 778271)) (node (lf 17248559293) (lf 9150593983432754987092) (lf 17248559293) (lf 17248559293)) (node (lf 61029942616135) (lf 9445624755439914237964) (lf 61029942616135) (lf 61029942616135)) (lf 3162371)) (node (node (lf 1515689) (lf 1026943873429831776) (lf 1515689) (lf 1515689)) (node (lf 14832738501) (lf 990890334647713818) (lf 14832738501) (lf 14832738501)) (node (lf 1135037413930598604) (lf 882808886426894396) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3227973))) (node (node (node (lf 900812294652559497) (lf 94567664803884) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1564857) (lf 1008916277895102488) (lf 1564857) (lf 1564857)) (node (lf 16846135515) (lf 1112519964609069148) (lf 16846135515) (lf 16846135515)) (node (lf 2040055) (lf 8781713137456840015942) (lf 2040055) (lf 2040055))) (node (node (lf 466969) (lf 878300893987373086) (lf 466969) (lf 466969)) (node (lf 95509714816837451367415836) (lf 900818892795314216) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 70925010313297) (lf 8191345235418162102280) (lf 70925010313297) (lf 70925010313297)) (lf 115457138711704186634747998)) (node (node (lf 6510092317) (lf 878307492936286266) (lf 6510092317) (lf 6510092317)) (node (lf 125908377215173) (lf 891787497708085256) (lf 125908377215173) (lf 125908377215173)) (node (lf 66527500755045) (lf 8707908114877520871436) (lf 66527500755045) (lf 66527500755045)) (lf 3293453)) (node (node (lf 1342130966965354530) (lf 1135043458626453624) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 778319) (lf 1112511166368432188) (lf 778319) (lf 778319)) (node (lf 1144045712696983758) (lf 1044938474622943292) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3244369)))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 909359) (lf 837756401773658142) (lf 909359) (lf 909359)) (node (lf 121510330785989) (lf 999906881429028932) (lf 121510330785989) (lf 121510330785989)) (node (lf 1007715) (lf 8117459212916736180292) (lf 1007715) (lf 1007715))) (node (node (lf 1216014783430770694) (lf 138551552508028) (lf 1216014783430770694) (lf 1216014783430770694)) (node (lf 3825541145) (lf 6641602571436743295004) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 8559919828922833928200) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 9445732885811436437596) (lf 16980599003) (lf 16980599003))) (node (node (lf 8043618172539877081226) (lf 1116999921246863400) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298010295745849426076) (lf 1035937877001551916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1876069) (lf 8191048000041778364428) (lf 1876069) (lf 1876069)) (lf 8658083937)) (node (node (lf 15369412781) (lf 1116999922857476160) (lf 15369412781) (lf 15369412781)) (node (lf 128106595131529) (lf 891789696731340812) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117020816129425576) (lf 8707745992987516633114) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3408169))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 105564794618024) (lf 1135006071808557108) (lf 105564794618024) (lf 105564794618024)) (node (lf 122609976533143) (lf 999907980940656710) (lf 122609976533143) (lf 122609976533143)) (node (lf 1859763) (lf 8560289157077627813956) (lf 1859763) (lf 1859763))) (node (node (lf 12147990681) (lf 1116999920173121560) (lf 12147990681) (lf 12147990681)) (node (lf 138001528627387) (lf 8264979100320919928860) (lf 138001528627387) (lf 138001528627387)) (node (lf 69825364418591) (lf 846751502105542664) (lf 69825364418591) (lf 69825364418591)) (lf 114852675792889672658419772)) (node (node (lf 121506572230797) (lf 1116987274916986924) (lf 121506572230797) (lf 121506572230797)) (node (lf 17114325179) (lf 9372062987713613070400) (lf 17114325179) (lf 17114325179)) (node (lf 15369789637) (lf 8117450174931155845132) (lf 15369789637) (lf 15369789637)) (lf 141304358969569)) (node (node (lf 15503515783) (lf 1026937276360065108) (lf 15503515783) (lf 15503515783)) (node (lf 1925325) (lf 1112518859728715788) (lf 1925325) (lf 1925325)) (node (lf 1941613) (lf 8191345245313766752282) (lf 1941613) (lf 1941613)) (lf 3440955))) (node (node (node (lf 84122371432583) (lf 3441023) (lf 84122371432583) (lf 84122371432583)) (node (lf 12685090997) (lf 1117015862554853472) (lf 12685090997) (lf 12685090997)) (node (lf 1549291054145634328) (lf 129750358917200) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 16712114389) (lf 8191345269503022563398) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429659287) (lf 954870333855924252) (lf 14429659287) (lf 14429659287)) (node (lf 68723570860077) (lf 8486529180390187106332) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332690051153) (lf 8117459179931387346952) (lf 53332690051153) (lf 53332690051153)) (lf 139104664527069)) (node (node (lf 104464276209814) (lf 1144021519413788718) (lf 104464276209814) (lf 104464276209814)) (node (lf 565315) (lf 9372081019704308629600) (lf 565315) (lf 565315)) (node (lf 131407277777095) (lf 1062926485121794060) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 15637881001) (lf 1144037463741677664) (lf 15637881001) (lf 15637881001)) (node (lf 14832738445) (lf 1112516661644951578) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 8707746011679214305340) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3162439))) (node (node (node (lf 24740957888517) (lf 107214867136570) (lf 24740957888517) (lf 24740957888517)) (node (lf 1564851) (lf 8265096191712208519192) (lf 1564851) (lf 1564851)) (node (lf 14967070875) (lf 1112519964743286878) (lf 14967070875) (lf 14967070875)) (node (lf 2039929) (lf 1062970465587003472) (lf 2039929) (lf 2039929))) (node (node (lf 1269787) (lf 1008913529518686238) (lf 1269787) (lf 1269787)) (node (lf 139101174472891) (lf 1008916278968844328) (lf 139101174472891) (lf 139101174472891)) (node (lf 794705) (lf 9445723832432693313544) (lf 794705) (lf 794705)) (lf 141304358985967)) (node (node (lf 1297089473536049180) (lf 1008913531397734458) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1026937276964839618) (lf 98415418146824) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 66527500754985) (lf 9445795892225754628108) (lf 66527500754985) (lf 66527500754985)) (lf 3244303)) (node (node (lf 7315365933) (lf 109961364504600) (lf 7315365933) (lf 7315365933)) (node (lf 16040845519) (lf 1062952873400696883) (lf 16040845519) (lf 16040845519)) (node (lf 1144045712428351662) (lf 8191345264005464424508) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 3211609)))) (node (node (node (node (lf 1204363) (lf 3539303) (lf 1204363) (lf 1204363)) (node (lf 130854635823270) (lf 109962438246440) (lf 130854635823270) (lf 130854635823270)) (node (lf 14832804037) (lf 1062957271447273523) (lf 14832804037) (lf 14832804037)) (node (lf 2056437) (lf 9445624786226239815748) (lf 2056437) (lf 2056437))) (node (node (lf 10109185075051814371347) (lf 878287699444989976) (lf 10109185075051814371347) (lf 10109185075051814371347)) (node (lf 12416622745) (lf 8264916049926136627228) (lf 12416622745) (lf 12416622745)) (node (lf 8265136760400524181660) (lf 6936669400828223897608) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 17114816699) (lf 8781713149551467921500) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241361947) (lf 878300894926897196) (lf 6241361947) (lf 6241361947)) (node (lf 4362592287) (lf 7084387492795500675124) (lf 4362592287) (lf 4362592287)) (node (lf 64328745951333) (lf 9445426597056309575692) (lf 64328745951333) (lf 64328745951333)) (lf 70926889590849)) (node (node (lf 125356406571170) (lf 117661167542358) (lf 125356406571170) (lf 125356406571170)) (node (lf 1044945627757707400) (lf 76971183071244) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117020815994978472) (lf 8117459189826991996954) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3162411))) (node (node (node (lf 10134560903) (lf 3449251) (lf 10134560903) (lf 10134560903)) (node (lf 105564660367504) (lf 1116994971833925690) (lf 105564660367504) (lf 105564660367504)) (node (lf 1108007568553853078) (lf 1112518863621029958) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389599349) (lf 8707908145663846449220) (lf 8389599349) (lf 8389599349))) (node (node (lf 98966516727954) (lf 878288799225069596) (lf 98966516727954) (lf 98966516727954)) (node (lf 9224227824150620029082) (lf 9298023790048298139676) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123710025162911) (lf 8707709954294892953608) (lf 123710025162911) (lf 123710025162911)) (lf 141304224768237)) (node (node (lf 14832607389) (lf 1144021519279570988) (lf 14832607389) (lf 14832607389)) (node (lf 9371810785588751483038) (lf 1117010368754810966) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 16443580645) (lf 8781532961585907662860) (lf 16443580645) (lf 16443580645)) (lf 141304224751809)) (node (node (lf 1333122667058085896) (lf 1144030866671910996) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 1925327) (lf 1153057303689166860) (lf 1925327) (lf 1925327)) (node (lf 7315693613) (lf 8560289133987883630618) (lf 7315693613) (lf 7315693613)) (lf 3350935))) (node (node (node (lf 92919001391241) (lf 83572548526104) (lf 92919001391241) (lf 92919001391241)) (node (lf 1548469) (lf 1135043455203901560) (lf 1548469) (lf 1548469)) (node (lf 1794139) (lf 135805658841168) (lf 1794139) (lf 1794139)) (node (lf 16980549813) (lf 9445723866517553774662) (lf 16980549813) (lf 16980549813))) (node (node (lf 14429708439) (lf 1008913529384468508) (lf 14429708439) (lf 14429708439)) (node (lf 35738221912093) (lf 9372062967922403770396) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838175) (lf 8781541966586139164680) (lf 8657838175) (lf 8657838175)) (lf 9445872513900345131228)) (node (node (lf 2080612377) (lf 963877534721294388) (lf 2080612377) (lf 2080612377)) (node (lf 1728707) (lf 806229004821676040) (lf 1728707) (lf 1728707)) (node (lf 131407143297191) (lf 8560280119092047478796) (lf 131407143297191) (lf 131407143297191)) (lf 3211529)) (node (node (lf 15637749897) (lf 1117018065000661092) (lf 15637749897) (lf 15637749897)) (node (lf 5436465223) (lf 1071955127940530202) (lf 5436465223) (lf 5436465223)) (node (lf 7449960495) (lf 8117459208518689669180) (lf 7449960495) (lf 7449960495)) (lf 3162443))) (node (node (node (lf 1206988891270258692) (lf 13423370384) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1564823) (lf 9150593950447406153752) (lf 1564823) (lf 1564823)) (node (lf 51133398294557) (lf 1112519965414375528) (lf 51133398294557) (lf 51133398294557)) (node (lf 141303956185273) (lf 1062971565098647632) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 50031738740763) (lf 878297596123529256) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100906021021) (lf 8486529186987256873000) (lf 139100906021021) (lf 139100906021021)) (node (lf 140752589668572) (lf 9445732839631948070920) (lf 140752589668572) (lf 140752589668572)) (lf 140204578824415)) (node (node (lf 319523) (lf 1116994971498381370) (lf 319523) (lf 319523)) (node (lf 12027736546106338197510) (lf 999897532694511624) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8121032745) (lf 846761397710192666) (lf 8121032745) (lf 8121032745)) (lf 3358995)) (node (node (lf 1417357) (lf 774704907478728732) (lf 1417357) (lf 1417357)) (node (lf 14698586323) (lf 1071960072789655603) (lf 14698586323) (lf 14698586323)) (node (lf 7449976913) (lf 9445723861019995635772) (lf 7449976913) (lf 7449976913)) (lf 3244381))))))
set_option maxRecDepth 524288 in
private def p36953 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x167c2ce850b0ad140ae33e874ca0530e6c2cc4d0d9b02343408f8d269b03046c0948d80a04f1d7c812c8470ed1408e1af83cca0430d6c1b9501f9ba21aa46ed4fb780e63eda400c801104a1f4280ed01d1aba049468b501d824204b46db501b8d3a1c1a15fc24b066a0afa80cc037202f00b480ac769108e1d7c809c0ed009d4046093811d02563452807c24b057d403631d8fdf06c20f32805c00503d5207641f881ca013096c0cc500787fa18ea418c8310c353ffe7ff8106a00b04bc05180c4a0070ac465250018036066a7ffc00f03dd3ff600281ee9ff704746894ff986b60e5c7ce4763904a1d8a7fbc0310a421d527fac4ed09113fce7e387ec80ab1024252405380aa00040294ff1825a3fbe2078f669e0b01c47824fed883a105c7ef4feb86b60dda7f4c0d31d793d9633a8f64857b092c15e47818f0221143c54fe785560a1a7f2c7f30f271efc3c94fe39fbe0f327b1c6751ec53f8678a86a49fbf16cc2d8863a9fbb399472983ed1c9939961f183e11cc93f6e03983cc9fb303940604fd78df617d27eac69905791eee1b0863a8f73211c3dd479f8f3e21143dc44d989b2122a7e9c0f3050d3f4615781ec8ee31efc3b84fcf824201f27e6c6f70be93f2e0bb8fc9904a1e427e3c8470ff910f633a843c9f8b1e8c2454fc188d61bec7e04fc388d63f0627e84cc9f7f04ac2454fbd86b60f4c2a083729f7701cc0518f1c9f73049c03e4fb7814611dc0884fb5805a01ea7d9c6750ce213427d8c6750ce2131a7d7c3b707623eb62ab85f29f5707540364785805a0142367c8250f091b0e36186cf0c753ea6021839307153e9e1db83b11f4b155c2f74ec99d9201f27d1c82310053e861d983b91f3f093c126802a9d07155c1c8838a89d71fcc40283f9074a122226fc4df09d613742748e9689d7137c73d84d51d05137e26f84f509d639ca0f0c1e101e601b27cec3cf083e0dc27cdc1a51d5d208e40788229f330f4c04544cf854e03d2265c4cf077a132a7cbc3bf078e13224c2c671066e2612383c6710e0d3e5634c86e08577092c17c82bb03163e4e051802a9f231a3433487110bce1bc27bdc07304963dea7c7c0910ee7013c3b988450eb93e3601a8f8b80f61da4423875f009d1fa63f483ae9f130d5c01883f906ce3e1e3e687ec9f0b00c47c1c07b1f030fe47bfc7710f7e1fca7bec2a1017d3dee19a82ba8d0b19bc3424efd8cde3bf27a5c76b00a21d8641b87608d1319bc34448519e962142410c84710413b8e3378ee29e5b3cb41294f7985563b8a7bbc073065e037c0ab42b384860aca7bac0731ee709cc137815691f70c6c19088f10f5a23ea7b8c85310a13dbe33782a90d053db6234815102053dae3ba87cd908e1f327b4cecf0ecd3d9e1ab8f5f80623d7c03c4efd8b263bf27b2c0df1ec70ff421e4f6186ae01ec7afc3671ebb1dc43df87d49eb71f6c41b87769eb30fac01e807d1eaf3b4c04847c78f8e1f2442747a9907e1ea27aac07305f63c6a44cc65f018921e643c88930e2a22627a9c1ad0ac9255633782a912a93d46337858f0d053d3e337895486770cec2f94f478176127a770c1bd04d63b843ca47ad866e3d1a3acc7590f59094e12082529e9b19c434987029e97214c41c4f499e8207023cdc82d0f353c962618f249e8f01cc125869f05853d163e2883d907e20f27a1c65b0dc53cc6039824b1e613d063cd882d1081056e3d3883a82b3056413f815a9e7f1da479ec8470f193cee32f86e29e73197c34986e29e6f1d643e34f359b72046c6af4f338a16152a798c32b057520be337865905421a0a3adc75b105e186a797c50b0ac93cb63e187a790961e9a4c2c69f0e0d1ebe3ad87af04d51e6641f87989033214c40c49558ca61a0a415c82d105524f64aa893d03c62612795c633050d3ca6349863a9e4f15641434f2581c60a1a761c24b1d853c8e12586710d3e18ea761c69f1d853c8640c88530f293c7e0c181b89e3b11c408846e984960af431382868dcb1ba430f86e49e37092c34c82c09e3319d406b83fd08753c5e337865514f13c5612582ba9e2719743734a7b8cde29ea788c6730362144c2b14f0f8cc2152a786c73b06621c1a785c0b9010f01c40434f0986a20d2c1434f0780e208341ec80888f9f20dc3e74f0587ae04f40434f03854a1a221c5c35d07153c063378efc9dff01c41e980889dfb0aa43444efb8c3e18c42124ef983fe022253fc2a701ae03d253ec1ad0acd29e6154868694ef29dc53c8a7d088629fa77bc2ab0d1129ee155868694ef29d453d844514ed29d6224844f14e93bd60da850b0ac53bce32a86809de321143cf4eef86ae148401783688eab01ec3b587550f9e0da2776c29d06a53bae3b687a3904a20023abc7570f453ba6239863a8f43211c3d04ecb9d961e82773c47707993b9601b80509dc7194c34247d7908a1f5a770c8530f5d3b7e196821e9dbb07440354edb8f3e21143b34ed9807a024a76bc1d900d52c5e2a78b169dab0e9c0f54ed38ece3b4642287729d9f21143c04ecd8f063b2e42387749d93208c407876e9d8f120432486b8815b02b40154ec587ee17da761c33705853b060c4802a9d7f0f4c1b94ebd854603d275dc6710bda3ae60da8568960715b42bd8b029d6f06b42b14eb58ada14242944eb381ae10ea0e6c1dd039a0a1a758c289058e0d1a757c5090aa1) (ReplayFast.packedGroup 6 0x44ee2d59056a237196488d5139881e3d7a89bc0bf0cca030289ac07b22673d741b451318eea409403d512f8b5e16b431d512d86fe08442a685f2a25710ac1be51298a2e0da2893c7b3101144961ad83d10799448e78e85f2a2430d9c0278fd988123f6288fc3d10a72408287cc3d121f144762d58faca20711ac2388ded1afe0fbc881511b85421a1288cc0a5080d445e012819a9f370fc47cd511587d6153c10b911386fe3d6c76c511187a214cc2a1836f08da12942e383cca21f11e431d510d87aa173c885c6d720471b1423690230c7544261998816a20f16ac882c2010ba5440e0a88090a203151c83550ff8d9618ea87ec3d50da2173a425c76f0ece1d5c768884aa1f70f441c990f98a8e408287bc21d0be943d63ba902500f943ce35385cea1e31d9c03f50ef8a8e3faa876c5f30a9a0dfa385c3370d3e1c2a86fd0df06d13b5676a8f98a1d71cc43714fc187e23f02874c3b1077e174a873cedb03d543961fe843aa1c706ec870c0bd0341437e28b85d2a1bb16ac2e9505da0ba0d9a86dc1cf047d436683e87faa1af10dc07150a788c2429a86ac7d521a71dc403c50d186ce433e3eb87caa18714ec2e950bf83e6430c85f50cd83a2066c0d0801b016e019a865c7d92193409403c50c78cba1b8a862c3d10a8e174a861c3d117ca2f9c2d785ad06ee151c31d84171fd543061e885390ba542fe1e885470bae126c7f550bd8df63e9a034c393008601a285dc6fb098d0afe35182bea173036406e802aa16f3b4404850b58d9e1de404850b3806a32da858c775012142be35385c4a15b3b2c0f550ab83fe0212854c557070d429e26a84889dcf0fdc77350a588be11841e683f71bd9428e1088092a14310247f5509f9e320e2284ed05d06d1426e8248066a1331e943f4509783a608fa84ac3d3010d424e7f78dce9fab06147ea5091900e206a847c57b00a1116633b80e508b10e062138380a11b00c4845c40f06cd42260c1802aa10f119c0825085883618ea841c25b209142061d6848aa0ff14dc2a4863aa0a7414c6e7507d9d9e119c83e810284d709ac42b507d80221dfa83dc54f06fd41e601a804ea0ef07440335075855e07ba839cd7f20e3028c088506f996e41b60168078a0d70f3c20f8feaa0d300c41b350678856214a832c5a70efd418e1c88f9c9f5b0fd47d64ff7806a02427eec3f507113f5629885530a293f367dd8d7e9f8300d47cdc21701253e6601a80929edb028c0604ef980f63b8600080929d631334757c69f066e0af2741c1511eda3996004809094eb009405f41db8aae0e2a0e5c1cb03b60a1a429c03d06f9212e049800b03d52126213837c908f00b4770484581a603d241fc3571fed20de2d98fcc906b19ac7cd483380e23be2418c45514e919ee3358eae8aa319ac2a8436786ae0d9a1b5c35706d50d961ab836486d30d5c1b4442f8cda10ba333c6670cf51bce33486f28deb19a437a46ef8cd21bba378c6690de10e061ac838086f70d641bd437f86b20dfa12ac24104a90df61ac837c905b0c6c758481784963f5240acfdd07be3992409c3f51d051f261fb8fc08f3b1f243ce47e1907e1f82135c83f04d51efe41f88148f4b1efc3d247898f7e1e223bec7bf0ef91ece42387b2802b211c00a480f905a205a403c84b10611fe642588488fcf212c409409f90a6027a3dec80f0f791d4e41b87528fcb20dc3fc47db906e1f6a3bfc8450efd1d3e422874e8fc72114403461b906a186a3f0c8330c350ebe3f283ae8fbf1f8c1d747b38fc20eba3d8c7e7075d1dfe3ef83ae84d71ecc13547518f6209aa04fc77f013d00563a880148ea71d4c00a474f8e9e005276cc3eb1db13de63378f789f2301c47cc4f53864e3e427a8c6731ea53cbe1548f509e3b19cc7974f0d8ce23c3278bc0731e393bde3378ef69de719bc7794f038cde3c0a53cc66f14f13bd63398ef494fb19cc53e411380e6044a087c073021d04560398114822f01cc08b438f86ba0e3a1c3c35d070d1c0e33887028587092c16142c184960b02385c6710e151c163388704822301cc088440786be101a045c0710115021603880848d0f19bc34346838cde1a0a340c66f0d010dc61ad83708e1319c438445658ce6159275cc6731d7115a633985688ac319cc2b04eb78ce63ada2b1c6730ac5159e3398566871b0d741c6438986ba0e2228ac3610a290dd61ad8374811301c40444eb38cea3aca21cc6750871110633a8440887719d421d443f8cea10fa1bbc35b06ed23ee18f88fa9d7f163c78b482586b63afa406c825101941862af81b8a0bf096c05f505d8f9a1d7a82dc1d30335416602787698ed21d7a1bbc3cf083a15241bb505787ea0f32236c46f08d941563b48774a0a70e5c6f7505187620ef424f504f8a5e14f431d504d879e0dce1ad83a106e51da642387692095412601f9048a09707e403d504980820a1a770c785009e0a5c77050478fda41164238769208707e403e4f219e4206f27cec35b1f391d963df8764a083196c370503f874a40f6359848aa07700dc3c2503981da13b40bd5037806e404a81ac65b0dcd40ce15180be88db11b431d5031801e041a3aac0310ea93f767ee83e707d23a027d1cfa30b893fee0938ffaa05f1d5c3c347b584d61f243da4783908e1e0a79ec12b023a36aa3c8c02501851d8e3c88763009d1ff679e87fca05b)) (q (ReplayFast.packedGroup 6 0x3f6c6f5812920aa45fc6f7911f1b9d3f6e6f581291fb6377480b90929fb737ac094905522fe414a7ecceaf09a1027669287691bd604a45f28be71be23f6c6ee835d22a213b48378043013a001400080031f3603948b88ded0f0235fc03980a3229a11dc015811702aa453a3c0c467028e040c3c08174813b3f6c6ee906f00861da46f584ed1a4a04a46f8915106ba01e43b68fc9013a01cc051802b1fb205140ba915f81ca3e6a7eccdeb09da04a48a88fd90a0237b40a78ae69fb305f423b915e813b1db43d18fc90ece3b3c3b48deb09da34940948d7f0286119c0a38103091205d404e8fd8a0df1da46f58d25025232dc8379163805a405601a9014a08b1d848094fdb9be234943b48deb02522f945f383eb007a458c8bf8dcf1fb6000c8bd8d7f208a0ed423d847920fe4082822cd250ed237ac0948fdb000a0fac01e800322f635fc8a680a3022e05148228090a303106c83f517b88ce051c85a81029fb734943b48deb025245fc6e78fdb22c600f41f5915b00f241546bf87671da2024485f81451bda11dc8bd9070a2ff0d6489c517ba2f637ba8bec0f3209145ee2a081d906ea02e405e91799f3645de00d819ca2eb1ebc3ca81c0a2cf3f7c773516386b234943b48deb0252458c89c8dcea2c737ac0948fdb072e37bc82a800522c641168228774a2c700f41f58091217e05140a38ded1afe11dc051915f822e453615790598b4e07e40f78edb00f9415601e83eb1bd604a48ad80791afe1d9c76887d7012242fc1be837f028a37b4213854f08ee37cc1fb902789a2132480cc6fb0a0d3f6e65b901920dd3f3681390368ed334945f28be71fb641546ee835d1f9a046408d8d7f00e611c405181151e2e0cd43b48033006a416465b47698ed20f547e681191a4a046c6bf84711fb63e746e7803120aa37741ae807322be45348098cb7008634947e68fdb1f3a373c018876907aa046408d8d7f08e2028c78b8115066a41546ee835d00e6457c8a69013196e2f945f39059a29e00aa7e6c76907aa41546ee835d1a4a41646e7803100f21d9c3b58ed11d9e1f3c7e6917500120da48b39162a2eb00c41ea808f22ce0da289dc35d227545ce0a78174a2e3053c270916fa17e45b60ba91659f921de28a1c75d22833b4485f4769a0aa37741ae8fdb1a4a2f945f38df122861da40198035196e450408c811b1afe01cc23880a320e204540158335229f3e6c0c180f322b945063b48033006201e48a787671bde3b440ed8df307e245ac7e6c14722823f327b6c1331ed93e6e0e8806c8ed300c47cd81190ed2046c6bf847120e2028c08a833500e60d745f28be7107e37bc8098cb7008607640f0802b00da060c8aec0f1050d3e6e8a78def006201e43b587610ece3b448098cb70086076c7cd8df2a297011c14350bf87de42fa8a1cfdb1f3a373a85fc14f01214156692905520b2373c85f83eb007a450c018915b1afe11c41ea8367081212943629071014604548a3c3350579450e8a587caa0ab3f6c6928df11f3a373c01890552286451a8adc03d07d6051c08d8ed381223b4c03c51439a4a41646e790bf87d600f408c90bea0b33e747edcd2520b237c41ea8fdb06ba456c8ae8dcf0062450c0049165023635fc039847101463f348af9071022a0cd440b82bd094a16bc20483cd06ce0fd43e58df31da245ae10b8094a2d30f5436b84210949459e28b9072a2cb00c41ea80790ece1dac7688ecf0f9e0da428b90731f9a458e04a83a507e20fbc0818df31bda35fc8b0c5ab1dcf01cc7734fcd828a051c7e65143a2ba373c018915b06ba41646f883d5228601e408d8d7f00e611c40519071022a051419a915f01221dd43e683670812205c252515f87ba0fc41e685ab1be5450e3b3876b1da21f3c1b48517228545768ad9017023635fc23880a322ae41c28add0591be2046480b8dcf006201e43b3876b1da23b3c3e783690a2e04641ea9143001204cc6bf814702060e9404a9073842e41ca8a1c3d51f3641ce8838df29fb7349482c8df107aa37741f5803d1fb6450c6e7803120e61dd481287cd00f20d9c08d84091afe456623890710146129408a9145866a205a8a1cfdb1bba349482c8df1007a0fac1ea8be517ce107c83590730a66150c3bb846d0fb612941be86c5084e446431d51038a8e441a7edcddd007a0fac69281191fb6373c85fc03122853f6e69290591be237741ad8fdb0ece046485f807c9fb700f41f583d51da23b640489103042e051c0a78df31afe37b42d583f71fb541668a28ddd22a2046408d8d7f08e241c405191571b9e416401a8cb7072a20fc6f75059a28a37748a88119023635fc23890710146455c6e78031107e37bc1ca8cb701da41628abc393083e455606080c501a6454e14f80f4a2a3405c6e78031229e01e46f7876b072a1d8465b90b381da41e280bc3932166405a8a7c0310a4245268998078a02f0e4c65b901720dd45161f5803d228a45246f7914d20e61dd4812914f1b9e00c4825514f872e453c0168cb6a29f0e5c81b8cb6a29b1d748a5ced120e520fe0fc883ea29345141f583590b4e07e441f8dcf079e451c3ba88210f66117c20f906b094a145c8575147807a0fac839d103012205140a39072a287450c03c5145823200f41f581f900fa450e3b38ed10122051c8a0c1331afd076e1fa81daa27f0f6489ec20d0115) (q (ReplayFast.packedGroup 6 0xfe43f690251782327c9128cb9025201f40f981f9013e32fa912c0a320d604cc29c8ffd197d005600a839aa44704f40455221a3e60fe290fc423210942ee1038539217500561d09217002948761f283f9241e1fba90dc477243304bc83852178a82074c7f581ff034202f40454015802a0e6a90ad20d24273dfc8f54015813a0e8400a8d2309ee15048358feb1bbe1024094920d0ee213aa908d01500f5483e3b090b2802b0f7c01b907b002a13c48f587eb0fde1f5c3b087e506fe15340768053037615047f5840908ba19dc2cb520d805a482e0948078802b0f7c00a8d26a41313dc903d03723d347a41fc50bb81163fac24d85d8a16f0fdc85d5075a16e1d727fec7a1204a169c0fc87b300f6117c002907502292f067e3842d197e14e48358feb197210240918467091110b63d090250b4e07e43d9807d00f603f47fe409f8a7243042ec81d303423fac34a85ad04c6421200ac02d006e0d642b591ff00f201ec08c81f303f2481c274812307f21fb43f587ef0fae1d841be837f2076013c21684290a9a06ec0d280e5052e06f43ca80150146030489b80bf06de106c124809f0cdb476c067c66f0b2d027e01b87eb0fae0df43368bf7019d00566c38bc10a72066c04f817d0029481e903853920d63fac5f58be923b9481e83d8dfaa40b074c100823e8ea71d4c3b552038a7243728cad0a708c24652067c0370fd61fbc76887d70ec23e64048837d042608540678846a40301ec8ffd02523fe1fb41fc441d8b5e16b420e84170c7547fe01b87670ed61f5c3b0804f08960df28fec13d025e32e464f91eb028e47ee85b87eaa3f313c48fbc14723eb0f948f883f8a3e71df43f951f18fd63b447fb51ef828e02428f5c4f107f147a63b287f29bbb37741bf508b8da21272692c5471a4941362a3904c9fc7205c08b4fab8fb61fba6f9cf7f00f137c67f9848e9bd7119c3d94ddd8ae23b926e7c0f31f5535fe1ae8fe2996f156c14347639da2473a23fc47702b9027623f8cb70ec6046404e8be5813242aa23fc47f0ec6046404e91e907ae37ac1da811f1afe41c40518115066a05141d98071006a373c3e58ddd1da205f47fb808f00560fc4108804517ca37ca6e7c09d23d20f5c6f583d31b9e37b6017908a9bbb00d404e91e907b237c42d3876302320f5c6f583b5023e35fc83880a3022a0cd415787d30f961d5c76881f1217e084410b8ded1be6054c5f2447f9bba02748f483d91be2169c01b876302320f5c6f583b5023e35fc838814501460f4c6e7802f07d647ac7fb847f0eea1f341b351ed8b5617d28f5c3570f661dfc3af87cb17cd47a63b18119238e02728f3c77d0fd13dae01783eb1fee3dac1b451e581420a1a7dec3911f79478e15e86a10799478635385d6a01f1a6480750458efe41128efc51721b94776211841b23b744bc2e951d98a1618ea8eac47508e6466282ec4611fe937be2338ff48ec702743b183d71bd60f4c6e7905d1afe04bc1da80a3022a103c83883351bde47528ebc75703e137be6f78099013947561e983d7140e3bec15e51cf807a475282ec09d0ec60f5c6f5846720ba0f4c8e78dcea3ab0fac04851218a02286a822c7fb1fe937be04e876307a6373c65b802f006a41148ea4be7805e44825f2c09d07a6373c01783d91be20edc1d88be517ce3ebc6f78eef0faa1d9402780e5017e096c15e82870d3e157c2fc51d5996e41747fb83eb1bba0fc46f98035011e08443b191d51f5e37ba8ead05d1fee0e9404e876307a6373c1ec8df107ae37ac77787d10f463fd28e6c1bb047141760a38d7f013a04bc0a2814f20e211dc6f64763a0ba02743b18dcf239a35fc09791d38132021a8e6d1cd1bd647462338147239f103c7fa87fb0ffe3b3c3e7810300060d9a8e6c09d23970264782505d996e00d43b18dcf005e472c6f5840f20ba404a8e5c09d239304f48e3c1ff011547163e68368a38713840a791c187de00f421591bf897220448dec77d217d46ee80281971f2145c60769170a373169c3d9511f872e447a3b1c09d0ec646de09791b28ec702748ce8d7f196e00d40a3809d236a37ac27680ed0f0205d40018762a36b04f48d9c1ff1f2146c625c842707113f8e1fa8fe2a35f169c0f551ad822a451408851ab87ae04dc04351a9851e199a8d3c2171db141168228776a34b0d0411e51a3866a04528d0c7f90d6d467e04c82070111467604c8832a337053c26d916e88f311ec23c91998a66150c31d5197884e1bec26851958f460eba8c9d0a7217e1df4402519188860df28c7c1471fed46368b28094a2e300d48b84ff5881e3fd28c5c3931f39462622f877ea30f0514838518581be10fa8c1c3ed0efd45fe20c912ea2a3111c0ba514f826645360518114a22b0f3408a86a10579440e3af902520d9429605290938862101a83dc54120d541ce0728174a0df063c015505583060a1a829c3d12205405e83f8fea9fb70fa483d4d25840206823b4d12f079902766928be517ce1da46f58129013a41bc7ed8001000600c46e7835b07a243e42a390fb20e60e5c7f58ddd1bde1024211841b07d63b642769115225e45ec3ba8df31afe3f1c03990a509113f6e837809d1a4a1da46f5812900f21db43d18fdb202e3774849804309da2f945f383d120420dc42a18409214e12246f6845f08ce0fcc6bf838900e610c48979124a02f) (ReplayFast.packedGroup 6 0x4cce0398f15058209bc30f8686a6631914129532f8e7e0a94771532d9162114c4da4f759eea2112995c4970a0d4ca633c8d6ea64f07440cd46918bce1c643489242a61301cc9845325866617d2991c0212643446c780819ca63f00840cf822f03393d5e1f28f5720d94c7603982fd1e354b3e7b886f0a063047c96b41e99de23b3c0f681e9075a40c27b4c467259e3da403e531b918215fc4714f7780e605641e483c11eee1d0439a84c6a20700b401a910300a14c6628b9148a62f19649895315865e0d4a76ac7671da21dbc3ab8ed4a6270a84343531187d61ec2987c3cb077208042ea530d8f3206f2985cf710f294c261998f14a60f1b742ea530586ba0d7c7f248859112221401553038e623b8a980c65714f520463be8810a5ff49a43f552fd825201f297dd21b1c714be612b81d5033105060a092f0a5cf4b9c22b46db8db618ea97bc4a3093e0f3436d86c908321eea97ac12f010d05461f78150a5e718ec7ef8361245d4bc6104808aa5df010c03552ed8fd64bae76891a6a5d300f47ed4ff39fe6122a973c7e50fdd4b9619a8286829704cc83840398072052c048484990921342971cf051c614b8669e81f51bad4b7e89b842501811f763ee877d234d4b7600d8f1107154b6e01e8fdb0fba1df41f88092a5b3010c1c547878a1615821d5c467028e04121d4c3a900220eac96c82b10f0e1d5c0f752d98562049408352d7828e05dc3c6878b0f063b4404a808f074a002408152d584be0662969c1c703060662968c0a101e2030a967c12302054b36775807ca597151429a863aa44b0ed491252c9851e09526eec02f0fda1fac3f787cd0fae1d846ee8368a4d30fac934521d89ee4872963c53b225b0f6410690dc8f6300f476887d7225a024a367c19b03420614130863a875f169c0fb82b1075e1ec43678757020e003c92751bda0ce00f48de87dca58b119c08f8102a58704ac26d846120794b060178366a57f0e5c81050918a1214842d290910cf546c623087e31da2136c85f814f006646c2934c7d71da200f44298091084e49a295ec03706fd4aee29d85d0a57304a4869c48b21a6201295bc3910a82408295ac7ff25671f3c1b252b18da6174286dc34d21b5422e23584fd21154abe1c890f8a55b00b494c514b808a452a955c3d306e14aa606984c8a54f02641cd52a58f22067a951c02f21654a8603080f4a53f0af408a520f8fe20fe282bc35d20ad1e3e907878ea53b046c92450a987ea42a294dc2a306a53f9606b843c941b09fc13780f494133f940bc4a07941a281c2228a08a53300d41f291e9a3d2013a94bc4f702e93e2e01a802d1f154a5627b8f88a28f04548a38110a5270f7c948c4f707f14a3e061928d804a0672945c2b102014a261648a30a50f0f3c7f55285884e4a0e1f5885282a305447fb4b078376014a54dc6dd0db6152a54cc13f018d02c6058802a85cb060c1e183c9008200aa16fc2df05ca0b5458f4a9795320b4454b82c715350b4654c82cb05a22c1a7b0cf6115fa15cc57d5281840248d283ac03520ea0142815c1f903ea382258ac1f503ee346a586c3e1160b13741fc4a9995322c1416d8b0c96231b348154b0ba5022c5458582c716214a069408b0d05a62c1a940c2cd05ba2c1293fc02f213a49f206ac1511b45034606a80d1005549f6017804ea4f700c403d527987ca024a3b9c0350ee6024a510c57f14413a0e7678ed107de3a0a8a4c03122912cfe06d802a966b154c2f94a71806a023a30ccf710cd20c9c92186190f5d29b65368b3514de11245384b35889a112c5a14a6d967a29b422a8b3e95eb2cd42bd8af4a4ef0f9404a5275807a0fac04b5273878e0ed42e751a98c8a46a27b0c57f0aea2d225a8c0311ec12d3e33986710bdd2d3601a8050969701141c54a778b0e1a1a418ca7710622d2c2258447169d2d2e5a6845116a120c62298831089a2d2a938c5831e39479606380c104924792937d26f0af615fc5a3526f95fa15e457c526d8b721dfa7abc0351ead49ae425807ca4d3051426452678fda47aa932c46107c21eca7fac467023e3fd2931c76b204a1f3c3f6836707f2102426984a0894f00f41bf44a189420ed42535261a04a3b449288078a4bf00c49054fc59f8a0eba92ec48b0f122012400c367100212223c2c02d006a3e640488785009e0c9406681a3108d496e0798259017d496601884f724af07e403d9255a04a1fb4929c3e507f11dee3b7877b00f649460008090a49f169c0f7524d806e0df2925c4e9081e0fe47c38366a49300c403c519f87b2467a2ecc59314f117462e883b70bb1491e0da85629e1b1a4c25e8f0ca48b11dc08941af80563e7c0d782868d2b1a5434b83cca4870c9c37852418036067a91fc3950086076a91ec35b079e0f323aac3570ea948ee34987330dbd48e61808352a46f1a3437852358b561752919c6930e0d136623084d8a463054423491e7012148be23583f7079948b60008078a45747cc76c4ec58df63b1200ac01506c60e6a6f9c1291be647aa914c03d0121489e2d086a70ba905fe0c0817f0f2d468e8d190708f2f06f43cb8528a44b0f1c2e951fd9d6a1e5e3f38796813f0f1c24f4015813a0e8400a8cb519660d641ef84f7013e322c1ef83f90fd63b4401e91fd217e024465d8145028e3edc64f4bc18cce3d141a34b6589fa42da04fcb6316ca)))) (q (q (ReplayFast.packedGroup 6 0x7fc5dc82ef18da07f45ff82011906493c3ab8c5b0ede0f9403e877b1f9e04640a28fbb17b91e7e1c9902085df07fc5dc81f3048609140fe820117fe320c927879f0486090409686b305dd301601b927c98070f7c95e4a6f88e204e4252414b829637d2429c2ab0d09052e4298d31029637fc2788c030fda4094537916f25f9300e0a58d0d1bfd29be4298d310252301460190251f8e4bf492f81f31bb60f4476d85470812108c20d848f14af44bc8f0414b94de330c1f28a571bb613dc1fc87eb1da21f5c8c58de9007a419c0488e07028a051c235814b1b15295e4298d3114ae384401883e514de330c30485ff1c1a384c91f8de922b607e46c5807b16a211c409980a30812498c08a80c50cbe3e5252bc8531a620f5452b8e131fea1fb43f590250f9a1f5c8ef8ddb006201e48348119023610248ac8d8aa3bf29bc661911f231638349748de89feb295c70983e32521295e1f2929107aa214c69887ed14ae414c6ed4a578f9a4094018807b06d207cc8ef48539bea0f9499688531e0a37fa429d2910fda1fac3eb8fc7265a4c7c9898d8b14de330c23e811f08ce13c424484091fea376c1e9839707263fac6f485071de6295c22288529feb4c4c7fa8d8aa63f4c7c996ca6f0132330a98fc09d09ee292c7828506a62704bc989531d87e60f32933c3e524cd4c4e5378be519854c2e1fc91b90fd94c26057802aa4ab0f8426b83f894df29bc6ed809d241f00bc90e5201806a42fa8f8c46109152f9e0998be69fdf04a47f747bb86be1eea8a1c0352286404a5e0c20d0bad29be53791bf178246dc6c551cd825e471a8dfc3e501392f065e087eb22573b448c74bc1a5220272537ca6f1c2234c4016904b013a29bc70891bf1bd240943f6912b07ca0fe42748bc0a37f34c4016809d07be4804537916f83f23842895c3912255450610891cca257182470650e186b211841f3877e802b0e4400a4a6f8a8e02748808dff225629bc6f483df227a13a41fc87ed204a48340768d3100a606ec10690e1227d44f61e88feaa25729bc6f4809d07be1d84877c7ef252129be8808dff013a29bc1ee83f31c0e135c1fc8a6f006a0fcc7039089a2821faa7bdc48907c21e8c9074a6f9db63dec69891011bfe0274274840921de13ac3b29089017202f428380ed13f2014c537808103760dbc0d050ef823242267bd8d3107a244f27bdd1011bfe02747bd84e907a20d6c6028c03005a3b6c20d8423225e0f3492a807b20da07cc0918d8b08f61b8c8cc85d69ef7027403880731a62362c1f28123242641b27aac3ef23613b6e1e890ee9d930e4c1b842bf87ca47c48f5410d821a0afa763c14f07de136c23091be9d5b028c08b4d0d87ca47aa5e0cf9d1bfd17de0a7916e85fb0bf488445f18bee0efc2f8415ba662056c8d449e587b2022a4f0c0a3021d27761ae8047211127661f3912a93231c244c28331062925e6323868f0b7a1ada4b1c07300e2252e8088d0c9263069c2f1867a92230b842e186b691c319042be888b8532199a42dcec90b891eb676d91ae8d230f2c1dc80210782222c348885b126223844ee8963122208cc11489910ba6252c39481e312f21eb40cf89e50bea3d542f389e10b823ab24e6c25f033d258e42d80210376066a470c85b0d22008488d819e90b71a4444582311322216c4f0931d12f2273416382cb12c6238488d80b7017a4cb44ee49cd911608c44c8822512960c741178911052227344ee8729068e1f143cc9336939b222c11786910042446c0ce48fb9056183a458c2910afe19143948bc090b7222c1188991044a252c18e822f12220a44348872310b60d1c3e287a9107a4cfc4ee911b2681216e4458231132208bc4888291044a252c34882cd05ba25e44b187ad223627944ee8f5326164cda348c88b0e1a1a444bc87ad13ca22c498e89e1045e08c411289111322252c3a3829103460c847a9885710b61e6479b9339058a4ccc2b581bc91631a444bc88b11e6226444989309129601cc78d89e105c23dec47d87ad13ca1c344e6896305120d1c3e08f711ea52736348897911623cc401089cd033522c634889790f5a279438682c5069e264419088b11eaa27844e6891105220d1c3e08f71246e176c7638333043e17840da89d89d8f22c41a78237139b1a444bc8f550f5a1d1c32c81d3262522c634889790f5a2794445834f13220c84162870d12c60a241a387c50f821ea47b888b10452252c2f392430c26094a458c9910f5a2794190870d12c60a241a387c50f5201cc129864b13c21a641618333046d1a464458691132208c4498822b116126d632b85d88d231a44010819b1262222c11488b183c6252a348c88b0d224c7c45887c50f5220f43cc933d13c21a3c3e187f90e1a08bc112891112960a440d1933f13ba1cdc4e68ec7136a195c986856b26264d0699d8962a67f18fc2bf8666a67b1cc44ee8295266f08bc1128911129615fc0d181bca63f0b3416382cb13c2258c47087330e6202dc4e6933713b922c618d870d26711a4618d870d11162794348885b1e6e22c447082cb267122c618d870d111622c44e6931f13c20b3499c533b8c96094a99cc22f068e0a44488531f861e125c99c48b18682222c2698749061e4ce498f849b016e26d422888b08d231a44112894aa67301cc038814311c20b2c686533788aa22c299ac7c70d6d) (ReplayFast.packedGroup 6 0x7a6158812103d243c20d7c1b3035d4ffe2078cf6a7fb00c424e84a3081204647ae53fb88e204e425153f9868205ea9bec25f26f94e0e0999382a78f00c41b490690a2e4f1a9fbc07f2267145c8995151888645429fac11b02e947c626d91f0a7e70ac40f453f187be3e129f7c17d03d54fb619582f7102d4ed610893b4a7d70d840c2802aa7d311c408b526da4da122a9f3c5ed098d4f9614e8286a7c7145c3aa53e1801646ba9efc5ed0b2d4f7677d82c2a583102496040c784b6031a265c6750ce2132a092c6b3024a122a9edc2af229d4f666d893d7828a330a9eac661084942461ab87d70efe42441bf53d38276097c53a9384a7a306ec9c24f218856267a384c3310e1103ae41a81a501d63c829e7c2110be14bce36086cd25e54f3635082c0a797052423484baa40f13dc01783df240d4d3608e82b126994f260c28514a78f102494745bb86ca16ec24353c5906e18ea9e1c02501894f06104813b04be4efe0628025033d4ef62078cf2a29b04bc8a653bb900e206c41a505f81e6417a9dcc42501854ede16e815aa76b05f48d753b38f4246ba053c0a700554ec67a08666a75f0924126819ca75308249d453ad849e092406153ab80064b129d4c13b01094e9e124824d0c4a18dc2a5819ca74b03c405080c0953303cc12c8a98a74700041be53a19986346a9cfc4210c754e760988114a73710ac25c539981a60a1a9cbc0f10142038a9cac467270129562078a54a72710241b24cb7872a078465b838aa01307548045391804a06629c7c2af02fa493a9c6c25f01394e262339388a717097c1895389823e12229c3c0d3014e3c5a9c2c20925a94e0e23884a49e3f156478f44b9829211a425c5381823a0eba9bfc0a3025e03029bec0a3026202fa9bdc13708e2044a9bcc4771d594dde1578316a6eb049c0bb514f88e2453a9b9c4f326e30d140bb536f849209340cf536d839e096c0d04d8180ea40446c0536b9d5a050a9b4c35d073a21fa9b3c3b5078e17529b2d365024204b46de53659b12048c6fe536387fa10927aec07f1eba0d9a9b0c46708c232a29afc3e307be337a9aec2051f294cf61ea86dd267a3f3a9adc673071d4d661cc806aa14f04a4853535787aa173c1e3849c9feb0ec47fa4ddd806e37726c5cd8b16194d56234877e960f097c95281a101ca2c1a8c1c4610b52460a9a9c0371fb54cc60e79330a6a30f8c1ef8e5ca69f119c2308daca69b11a40a48104a69709241258316a693093c1258114a68f036406980bea68b103c5a853438262461a9a0c0a30262097c062533f88f6443a99ec3c709454ce6207848ea66f19e422e533380520662998c25703414cb61d883bf0bad4c8e28284a2a63f19d406f8286a6270a1c0c192d4a60f0c4c0848318a4631b4c91940cf8ce6033a3a9c3691f0e495206dc0db0ea546f61f79230a2f7047c8bd4781823e1e028abd1571f3926467a689909223191c4884ef987ca3be27b4c1231ed10b7e1f591bc85a30b7c16852df87be47aa8ddd1bb22dd4b26017901299070804641415b851e056a1d5c11f07554af6779932287531c7499f401380260ea2833c3eb20cd42ee1ec90baa4730a7491c521787a6485a86bc04521ad49f610090c2a4bb0cbc94d49318ada24c2914c28f2661129e1f584a6a44719149644a778cae29da41ac571106947861eb922282830f5c0a051df8e7a3de28b7c3d31fd5456606b8f629fab16c47ea4f2f8caa3cba7fac3bf0ba93f3e36e83d5040a17527ddc25f03413e5636e85d09d6f19d41c74e1387aa4c1a490c1f51241362e7c3836899070f540ef853b0342441c0cd8183030a17443688d8b0036320a6c5c3950ad234c688d85969907320c0364c8581a60572641cf790b3d31f636e8a6e98db07640374c5b88c212e2620c145022d16d635085b497ff1d9c3f184ba97bb179c25d475381ae10d496f42478cc6152a122c247048a00c43a9924886770cec2f7405580aa316a120c50b0b0a3ada02ac3e500aa1fac948407789a60fe202ac24118da0f947688055184a3e7403b8bdd0266028c2389071028a48a48ab8c4080ef3b441f28077231e2e1a03bc055184a09046368c7d1b162ee41238245231634c4620807706b200f43a74055848231b463e83e51b162ee4642805502362f7202ac11908e207e464183d5024e13dc5ff8f890dba0152642cd8b177200c41208c6d18fa0f9403c876b204a1f3c3f68d3117ba04cc1b483f924c616fc6428c829a633b3c1238243028e0402120cd8b1772090461288c780620bbe1f2924a848331f46c58bb9048207d45ff424187ca0bbc6c58bb918fa384c5c38035005a091c1208119026234c2120c25f048e0914120812900f2231c3a94e1383a207d45ff825f0342151c0fc8c8298fb362c5dc8e0d204a01ec7da8031170e309463e92fd18d931f67ce906b072e151c63e8609190538462a083749c1b1fb46f4c3e52521321627484f518da1b446424d8b98b60bbc6f480011b163e440428c25013200bc5c34d8b87ca362a703c0991bff0f4c4194de985de37a401a8b87233e02646418089010a0f5c6368119048604ec0978bff17ba13c4359846724ba0eaa6fac4f1091137a61f282ef048e09146c5808b1f220f5c6128c6d06ae1d3c6edc7eb23d5362e1238119027a04bc6368d31a2f62f72661c1331f750bbe0f98243048a)) (q (ReplayFast.packedGroup 6 0x339c08c811b025220fc6d78e7526fa4e1c2674bfb83e63e9c864811b02524ed46558cf104be2fea864c3e50062452403c85170ece1dac8128ed10ec21fb4686935d1f3233c27d3c3e5011e00c46808c7918f61e125fdd37d19861b747f4930697ef01d404d81f3011e0d8c92c809d03a62fdc29d92bb240a08e49b6819b065a0d4c0c1821f0e7e1cd4883859f1f4e0e6a5fbc3e500622fec65f8bf70f0b4ed48648784a76b0f94018940302da0fe292cc075013607cc047803103a6516ca0685170a760da43e787ef2292046441f8ce91a1213ec92950138faa1d94809416d82c605b47c74f958a2e3e528d2c605029545f63e587d51da21d947cc5141806220fc0dd8b4ca1231b741ea85d69f332d348a08f988c5718ac2124d31828a1d8a122c14f239d023e0fc824527c6023c0189259013a049c03f876f0ece1dac3ab8ed11d9e1f3c1b483670a421024a248daf081e39d4051807318a2313c7b68cc3229e03c40798145066a0a1c8e789dd1c9d2986035917d00dd207e1fa86fb098e17d421883cb076e510a3aad45d047208fc1968f09253515662a693ce848b023c3aa923f24b207e40ef93e300620274093807f0ece1dac3b68ed10fae1f3c7e48367048a156440f94668ab3091401881f927c6496404e812700fe1dac3e7836708120da428b876d1f921d9c3eb8ecf1da21dbc3ab808f0eaa48fc0ef8559103f4a0c76c8443088e08448d2817a8ab351249da8d9d00e6028c7b68133018a2814432818b00ba00aa122c03103f24f8c92c809d024e01fc3b587cf06d2149428b83670ece1f5c76887550bb6023c0ef856b00960d5c03a94710ab20fac01e84a72506473c76c8039048a153433581a70cf60fec0a2814d042217c42cc9091103e3abc030845f0f3a1ed49b581bf01de29822acd471006207e49f19259013a049c03f876b0f9e0d9c20483690a2e1d9c3eb8ed10eaa023c0ef855922b600f425391cf217e15340a28dad0b321f240308d30a8e300c40fc93e324b20274093807f0ed61f3c1b3840906d21d9c767876f0eae023c3aa923f289236742ac9467881e392a2acc0a300e63db40998cc3229e015c030855911a6031419a82baa1e3446c342865503391d5692c81f9011e4f8c018807b0eaa2d4404e87670a2e3b44a38946722b6473c6d98145198643c2a33c1f928cd51c60ef93af006201ec3b38ecf0ede1d5c09394671ca6317c1ca804328de51246e780f11b6643c403980a31986453c4ee92e4a8df0e540218f9aa8db0a1c58c823d28d70cc42fa54699d9607b2a33c5a3281151963608748a8ab110c94147b187d60fdc3d84b1984365152493c3eb07f115660ef8517019e03c4079805700c224a449385990b3e3e7c2de855916320a1c997821d046d32de1f98cb6a7ef07440fe803106c650f4a06811927ed4f8e04781d127c5518e0989070a8c319cc337859ca81300c4a04545f869e08faa2ec249049a0662a2dc34f212d51663e787ef1bd1515e14382b5229d515610e8286a8a70f946618145239e13dc9104f7f9efe497aa28d34701e94ed611c93b5033551361b483670a2e1024a2653e383f24f8a9bbc25f26ed513e76c85e3094d51360fe825f027e4efaa25c127025232e2a24c1472869511e77186850cae1292a19ccc3229e45149c14be781462f9a9f2c24927c920fe018940d04be4b5428b802506d202fc3ea80e50eca41e2047c08f24b250cc41f8ce69c1b40947064b0783fa2c1aa22c0312881510e97993fca88301ec81287ed0ece3b441f28f8d1fee50fe0b39252a87b097ca0692d5004a061478780c4a8770d3c18c53e3a7c65032a1cc1fd034208dc1a7911aa86b0ac4927800f0201502e39e911aa7ff0d3c11b408f80624964a1981f916a201ec3b38ed1011e3354a1a91ce811f4964a19803100ea026c04781f90eaa145c2d381d327fe502a908c03124214ffe2ab8239047a17c42cb81fd27fe0cc41528352a86f0f9496b540387ca1fb43f587ef204a3b443b0906d1fee057c83c53ff8aae17c439c8596a5af13dc7c2408f80ea026c01892d7280650cc9ff8b5100f61dbc3b387571da2023ca1ac40f286a338a047c21127c2023aa1ac145028e50d29ffc1f303f6425c1a7809ca5af0844018940303a650cc67684f903f21d545a8807b0a2e4ffc3b6940d1f9202741a2812726ea4b5c0a2943599863292a19c03103f24842a01c211006207e4a01543183a24d62998c1fd266150be2ab90a9169617bc19d843b0c621c1aa16c1fd046d50ae021838ca853452c21b838e9f1f00d47c754278ce217c2243c461090d509612f8a748f0b1d7c3ba8784a847145ca0653ffa7fe182c2078ce2a843330c6d94a7594ea4b52178c34105e1507e1088faea83b4694176541ba46617d2a0cc25b2295505e3f694158f4207aaa09c09d0c16052aa08c1fd013934c63aa8b510a2e1024698928ea26b145c89a540f8cde19c43a5540d83fa3eea066c3f1006a1d9c3b58ed10ec2024404980cd009d076e1fa855703b62d2c10c81cca81733aca04c3f1280f085c425c84b00f5501699f8116a8070f9403d876f0ece1d5c76893e10125500640b8eaf0e914bbe1ca92eea68b4d146714f5d8062103c0968f5ca1e3103c73c43258a7e197c0d041db87ea155c0ed859d1696011c33f82870433087437e85f0819b03341928219108d) (q (ReplayFast.packedGroup 6 0x3a6047817f006201ec3b38ed1286e03a4728417f811e1d3c899804306ba023c018807b16a210243b587cf06d2145c86481d1275e1db47e49145286e31640bf916b1d1a07a46d880730266028c7b693a5260e03144ee802b00c2062c3aa41e998b200c403d87671d0607a473f821108d613f440f516b868a13e40bb5145a86e0272899d4371d1543260188119169a2f9c1f2914497cf046c0938d86874f032c2678b07074e023c8a0803100f61dac3e78be719d237b473b4be7806201ec3b587cf06d2023c2bd910322650e9e018808f00f61dac3e783690ec24b1486483a717ce0f942bd9103195a04cc8a2d14f1986451493143a78e9e00c403d87671d9e3b443b787571d0607a41588211074e45ac8c78ce8a2d700c403d876b0f9e0da481287ed0ece1f5c929860d0af615b42699103094e2e145c18d0719f6342466e846b103d432603d876b0ec245ac8645307940a2a74117857b15192f9e6748db1006a2f9a962ccbf288a0272908c2af02fa07ba8ffcc57222d43de75790f7102d2c1e26780cb0ad64fdc0fe80cb0ad62c1a8b5c035211d427623f8114a0ab18340a54f5f87e23e3a62bc1cf038a0a1a267c0cb0ad6023c01884cf03a23d7c8a480790a2e4094a0687ed1bd2315a7afc1f303a251741b18119213a046c8a081f517fa361c8a78cc3066a0af430f862f0a964db49938183050e054c70183ef013a0d8c0f98119213a450408d81d128ba2ff46c3914f19860cd415e84f70c3e18bc7c4854b08124db499393a520a9133e0658f5f099d39960a38e652589133e2b581f3160e023c267803120293d7e065856b03e62c1c0478f5f2191450609381291bf543260938cbe9ebf032c8648b4d824e0272583c08f00620d5c5a69141229201e47af85170ed610243b08b072779450612f808f006204648b591410ebe1f348d2c36906ce145c20493bea2d704a46794b4d84be023c0188363027e5134a1e87d50376073c3b88765169a01e408d8cad198651449be513583ea383a526ca510af22932899c2ef19e543269da91490af6440a84ec1d128793e9e1b485170ba13e5600489d897ef0f542e8936717ee128a62bc1f50139133e0fa8cbe819700c426780cb1f4e44d45a88c57286e3e5262bd35d18ae00c403d876f0ece1d5c7688ecf286e02746d7812721913e9e7d380cb099e00c4899913522d6077c018807b16a21d9c76887d7286e519c76c84a7042215342cb8201213a4aea8b5c1df00620e54021859f00da01ec3b587cf22d6469403a8d810286080454e51a583be08040d080b7279d45ae10288471ef2174289cc5d10ba6437411f82390b5a4cbc75c8596a267032c6418fa6a13b4cbc11b4fa7899e3e9ca1b921126893e9e06584cf006244d47d3807518ae50dc04e8ffb213a1dbc3b387571da23b3c9088ca521930ac40a383a71cca040284ec0311f6a01fc0908ca4874f0e941d38ffe9f4f00c403d913326b93b569d280c5049e0a1a63dc3e325ad136635684d898af0f548a78cc3066a315a63cc153050d315e9ae82bd102e16bc2e74c5387be47fa423c20525610a5e1e384a48197133c0658297011e50dc7424297852e023c018943700f61d9c76880e91ca248fc745874f8b52502214bcb51011e103ca1b8e7682ff05140a38fa681d3456c9ec91ce8197133c047803106ae03a463c8c7b1a023e347da80350ece1dac5a887610f9e2d341b482970c9a05fc3a78ed50196084c42340e9899e03a4047943719d103a60e9808f00623e347da80e50ed61f3c9e3825f00623ed43b58761169a40943f687cf16a200d47c6909d08a203a45f392531b62315c629809d03d2068c423c215108d42766f6845124a639da80ad01500f1133e0fa84ce9f4f330c6d84e0b8ad2165a65bcb4f28d92fde08c931897e7046c6dd483f969a145c84e44cf83e6023c01884cf17e620fc04e8e0907ca231c6fc83d517ee0464099914900f2361428b8767028e4374768916b1c152fde0478e09118e37e41ea83e500622fdc6c2811b229201e428b926321ba1b448d28e0a97ef231c6fc83e51986453c19a84f71f12102440b9382907f0d5c65b883f17ee046409f8f5f1f2b103c73a4bf7907e0d5c5fb8e75025244e25fbc1f317ee3e548a44bf787aa1b746288c4f03e6046c6d78471229e4e0c0e892d522d20ae420c940d0a1e18ea41fc031260e07445fb883f118e00c408d8db928b207cc7d3483f806220fc9ae4cb7811e3a140e8808f118e3a6409f81f306c650f25f9c08f00622fcc04e8cb7260e07cc0188c83219200c46c09459279f028c1b48517267b48948d685d0996f231c0188dfb196e4c1e08c90c8996f00c465b8d8724b3046c8644cb797f22ff41f28cc3229e051419a84f71f120fe420487eb274a3db4768815d01e6473c8248cb71bc92fce5f981df0f09432670680789f4f028c1b483670a2e102491285d1022a3e1e17d80c497e7023c018835717e6046409f8f5f00f240943f68bfb9bd2103c73b4bf383be07cc0478bf318aa316412f940d25aa4b4c28b80252292496c05f811b025203c46d894571ced2fdea11914897e737a40ef80310fda1f34a11836897e30e541c4483fa67a145c26983691f0e494a3c2c53b2819133e0188bf7099e027465e8bf117e60f943c244cf97ee01d404d81f317f6339c26791492206145c0dd940c899f) (ReplayFast.packedGroup 6 0x21a45d388bd982e1fac686486984ee09ec07b8157117e01c40a383e50c661894126824b0492093c572809910d621a450b8a15005600cc048877516b64ea437388bd17d12d6e7e383e509e2047c23387b30b72122a572c14707ca28f45be84f1023e119c60b878b0ff605d424480e5294928f60a383e51fee287676889fd8fd637a2478c3e5028e3fdc3ba8fc7006a13c408f846722f6122c00885b90f6522fe0a38c69117e02648fc8b82917f18cc312824b0492285c50a93a917f21b9c45ec2d3143903f607e862da39609b413d8249049e525a07ec27704f603dc0ab814704962ecc07e8b8f15ca0ac404d8a1681fb09dc13d80f702ae051c1f2824b027e22f4316809b16b621a450b8ff701fa46e43ba462d828e0f9413c827704da18b41248ed5083e13dc5c9835724a623c43f680fd237122f609f827704f603dc0ab8147117a27f445f809b147a2a02509cb6916fe4b045094ae5971e0ac44784a139826051c1f2827704f609e407b81570496026c5ad8869142e3fdc158877d171e081450881e703c6284c10f85ab1c262e9c23387e891e7107c9d648f1849623c450b8ae511e628f2609c11b1826528492cc1f31a63383403e4c33827e4d2a609c11b028e3d5c609827704f603dc0ab824b013627f450b82b1027e2d8a609c3e51826496260bced11d9e3992609c001000600c48bd8c1317570804a554b7f96d22dfa5ccc1450496093c5c5814f022e11dc5d5447f84ee09ec125824f021e11fc9a44b8d83ea1d3a5bfc24b16fe453c5c6910117892e36125914f07ca09dc13c827b04da2e345cc809b16be51149da81f31f3249225ccd4a325ad2dfe5bf8b992932305c5be8bcf00e6526c6198de905be1fac6988c64982f0f9468681290fda1fac8128ed100f201f400081f30122305ca55c24d0492151c0cf549987ca092c5c58ba7172601cc68693bf0fd600cc76894aa9733092c1f2949916b62e2c5d380731a1a526c3f58b991da200f4a55d0bf01222eac0a29378a933231c5be92c1840252825bfcb7f174e41d6016921c96ff0f9412582bf242a2e2c0a2814f26f22eaa5b4c207233e2da483a8b7ea53342fc0a28c64a0eb3e7c4f2907523c204bc5e75075805e093412483e5028e41d40dd81989f3f13c40178d0d25321fb407287cd25824eb25bfc3e523c22df468687ed0fd61e0c76889e51cca04bc5af4b69a33e081c5bf8b69182e0afc8f08c12982f092c1278145028e053c5e29495182d2dfe1f2807106b63e7c01982071f22467c125824f295652b45af813716fa34343f58ed1217e0244a4c8b7ea95b01c41ad8f9f0066051c0488ed10fd6343409e8b7ca95709e413d919f00e20d6c7cf80490066081c7c883d929563fdc8c790bf01260514a5687610fde3434632813717a611ac10b913b17bd3196125824f179e525463254ad849203b402981bb1a4952ae13d827704da092c76887eb1a1a04f4097813b02ae2f3c5f480f5028e29a615880ed14d152a60e9945ca92f04f4a4b4f0b81320e5c0ef92ab1e1601baa53c1ff23c1529620493aca94707cca504f99805a0f943b3876b1da21d847cc54a183a25172a4fc3df24114d2e36e934aa93b0f5489d549b86ba010c7cf428985120b1c796882ca9330514a4ac477022d291609c94948ec70f7c1fc87630fd528f602c8f9e946b28f451a82c71489525e07a80be841f083c4f2549588e24d22a49c0c1053e0312a48c20503a614ec95d830d0341476e1ea91db0dae174291ec1fd0dba4aea857c517215e1272286c41f20d60f3c09f846b214a48f4252850d0d914e763c581748573028c15c939ca86f04aca1b5465869a1a12588cf0909fa2c4431d86f928c94e2e0fe938aa91f198c31d425d84ba14fc0d0548d8a8e0dcaa45c60319e152263c281f51965521e2ff8c98a727145c9c954858c063332814c603192d29f629d85ad0336060c2b490288f0f29f43c381e8a907033c89754818c0634ea888c11b1b2129d60fe81d304be29d281dc3d106b604fc36e8f9d083e41ac88883bd09493f360168fcd209529d6062802525a9013e016825f006e40ec02781bb01ca29d2a3fc1d30a825032a3ecf9d20d651ee2a083a08f0b074c3c254798ec24b22a3bc517108d51d61018efea8e71d5c8d754718402151c2e84d018bfe180c6805209805a4822a2dc1fd28b5519e01b87ed0fd61fbc3e687d70ec20da460180510a2e15340dd85968db70f5436d53578a2e4d5aa2cc6d10ba1515e1578116a8a3028c9ce50cfa19e4d4a007c00f03e1510e14c81bca86f1acc2475183a3061fec8f854098c1239aa9fdc7a1000a46ba9fbc0a31ff909ae1a1826aa74f517410093a6a7c702ec0d053d98c1239ba9e7c12f21294f1e81287ed25254efe1ad8f9ea77b17fc3018e68a68b17fc70a53198c621b8221fc0d7087d3e566ab85fb1aa9202e2158149097211a408e880910161e0c3ed8f9502054c1e0fb9434a05f40bc08052c58c0635ba5c6cb8d17160a1a8d2c60d1af1451608e8d2a97e704a45f94fa780621f347d351338da23fd2864d305098d3dfe7bf92de8db71b749fd46c98d921b6a795c6271e552fee12f91a4960f04a408d8ca6903f1dd43bb87cd0ec2133e847836883d33c440cd41058202041400783ad03dd03a606584cf160e0e9c018807b204a1fb45a8808f01d22fea0bfc56d094d))))) (q (q (q (ReplayFast.packedGroup 6 0x17fc3018e031c02447c0658dd29e1707e47014cbb8726010c0ec854100da314e3cf83750762427a5f7c12f01092fb63f68fed0fd52f4e00a809d01322f9441983d71bee13c40978d8302b2051c8904b6987a63c2a558c20d23c101ee0c2855d17a5005600a809b197601ec7018207013a279409791e11b0647e46fb407b99760274922809d07ca01ec69483d3197637a43f58ed1231e2ac48e3407b83f232ec016809d17de2fb403d860b0c1217fc0a58e011c0a023c6e98c5303b70e440ed4015997600548be8e0316d248847024b69a4c2374c1e98d29005a45f47018035013a0f941db83b124c601ec3b38ed1012608445b48de11f5e3e625b4c02d16d201ea930d17d1c0602741f2802f011e34a41eb924b1bed45f604e83e507aa0f641e88df71a52374c016924a96d31d9c3eb8b689f3318247004ab1825e360a00ac09d002a38049308f991ba6414c5584f99802a380465d8ab11f3207cc04e802f07ca00d440f8fc11c0a43748be9128a4c3180c70240159976027400a9245a41e374a00acab1002a43e27cccab1197620cc694809d005a01ec1008f98956332ec04e8e0324c2374c9318ab12489498e0f98eff03f234a2930c08f248b20cc6945079806a0244a1f9078a44317fc04e4c5398a637828f4c3df23d1485610685d2a03717bc19d901a9f1b00b40fc8f8ca3b307e4a0350e58fba4ba25a5cb4b21c9464e25f90e4a2af1e940615137a23602fa7adcf5b2505035606a8e60a1db006c03550d5807a34ca1b5c03121aa0daa853d4790eed42662048f66a11711c4099849ea103429c0949193100a00043b8920a857311ec15c4be98146455a537cbe914dd137626e83f91f56419a5e4c5af077e010c7648bc907fa0e22836d36b2489404e23b807306ba4c727ffc7eb1da2305a7f6c7831da239927ebc3f300860e2c120806a9f7318ec7cfc41b080d3e1e3ba87d9289d3d962398475078e0fdc37d92350ba617bc36591d89bdb37b4017803520253be67f68bc29dab1b4c91a4c65827e128a03fc02d00fd30f609a92f0986f0f5484545138362144c2b24c17828e473a609c07d0ede1db441187a3181b42042e24be9827e028c7c3914e97bf15fc8d44bd9854a19545eac7430d092ace94d832d141a018411c4aaf8e3e4eda556c66b0a124eea315cff50be91876051905f00e6187454b8efb209218ac05d80f1050e072c0c1819d005619843dd462b81463bec89b937d084a0ffc94f461d8c3a18aa54bc6390c4a1092168ca9705a22acc55682c9155d2ace16c82cf15652cde5ea8b37165e1c645aa4b378e2e1cb459b4bd58e521c9c3898b3297a716b428a4bcfa7661dd25e4d1990f3d2f1623590b71eca1f225e1c35b079e48ba5d9c3d50da248d25d3c035028e45ec0018f8e97330f7c90a47a58cae1a123c4c7890f4a3ffa5c9c033181903ee198832b0d4903e61f2842d0eea169c0fc904b00fa00140008007012203e407d9099249d2e3e81283e503f2412c03e800702323ff2216d0252096001c2164b8b8ad6032a5c1c7d7094d2dfe1fb8fd696fb08040e9853b034129762d583d5245d289652e85751449288e2b9857f14452da61ef90ec96c71fb43f590251da23be202dc05b00552b96018914900f604649314abf805e519a55dc3d10a72173a400c3a5100129ae10594aa94c704d423f416382763e420afc16302ce057c55e416394d6058c5314a31946228e41698a4894270834a554033942600ca50ac071293523d603893be81fb07fca54403387ca03f40198869828e046c0b6cde9011b1fb493087ea806703f40198359007a05b40468ab116be21a45c1408d82da03f4706808d00fa046423f486987ca092c127847f023201f43b3876d1da21e8c04890bf028a285408b8abb18c905b607e81f302da07e4a508b8282db01d41f2804b005a026ca018f9907f205b4836403381fa00cc434907516bd21a601980fd049611fc08c88f50ece409476887ed10d207e45588d0d229e2df255dc45f09e249b2558c02d288121a65c180351eae42fc0a2886891eb0464836807d170604c40fd8b62806703f40198767011a11fc08c94a300f90236a5081fd03e63ee45e14033811a00cc07e88f5142a462c0748bc4942b092c12793e891eb09dc13d824b229e055a019c08d1da203f41f2824b049e2f240398471022e05140488033277e03a4603408d9da20f94125824f011a024404990bf028a28540a288691562085c5ef923f0c122f52434c24b049e2f64a4a8c72811b03f4019800110d202346348bd900e64efc1778c20811b00cc0058ef101fa0f9413b827b15764efc1c983c100e60f2c1c48157179e07e48d7821709e246c4108808d17be23d45e984bd0be92aee07e808f178a2ac6039949a90d300cc5e48c3d00e64efc0478c0681fb21a445f80fc942b2f24a4a8c36917f07fca5040fd942a3b4445f80fd07ca2ac45be803525323fda558c0fd10d222fc558812f01fa21a445f8ab117b213c4136827b1a1a1fb47e3813b178603d4a529436956311fc5e78b5f15623e7c5e24ab1979e2f6431986250496092484a8f91040608c43738bc30d6604ac55d8ab1058e2afa50ac7eb117e21a407e8a15025e11fa50acd0d179d22fe316886981fa092c5c58b99229e01cc1f28ba709e248845d383e5012200cc00093bf05de2e4a07ec3e501fa) (ReplayFast.packedGroup 6 0x4ad66eb9016a3ab0ed48ea4de587de3792898c031226242fa956c3eb2506380c21383c7216d4a7e0658d2a9c0300f41f58e00a5331a0477986530b9d2d6e1f2814722f602440088b5b0ee949b61f287cb0f9e3b443eb87ef24c7473c94184b107f141561ef8e0320a91c0e04e86090e0521460518b8e8e0737540478d2a8a1f143c01546f58bce1c4c193866710a21bd234dc69b0e0520062078801249546c61ea846b0da230dc2518409236137c62788df123d5027e1db809ea343468441d480b8f061e84a1a43e787ce202a930c35b073d49161588d94a30b108c8b74c0d897e4612410cfc710423032916c40f256a123a31ac6350c421092580c575160148860a781471b7d2bfe2bf85730af22bfa2c4c5891ea1478e2f091e2a413176c75c51e98bce478e3788611105720ac42c420f8276083a8eacf15057a028c23d8bd28ed30d6c8ea87688f131e2440251bf823e1e3e3c0814700061e3c0ba51bb88ee48648a68155187a478a7b3c3e511792abe7b39025155e1fb449351b182323d9a865c02d2196129a8d1c4e909121e8c3f89252a2c7458c906519387a23b228a8c3ef02523792890d1992041445608d8e830ece4a72889c03723d12f0e7ef8bc2a1b749a4852c3c7262142267688d8787c211846c34aafa2421d9a200c40107fe0452414c81d10511f1e39182cd068e1f1c4bc46bd8afa2aba35dc6bb0c261af258fc2e705ae2c7a83ec3471e8a46a2590c2c905c20b645904fed84e20a0c07a406980860e4c034806b1e320904a154fdb9da227627ccd08916193c7e1c9804300d907260e48f1e9e2f07f486d4e0f825e46ea03dc53500f537ee05191a284bb075c12e4dd788e64292696c03f272d32fe10092ba87530a641d44c5581be464a5fec03318a92fe609f92f697a701cc88a46cfa75e1b3a26ec0a3234618721d3c11922e104de04e83a71bae137409b8cbf07263e745e98d2d03fe0e9c6eb8137197e2f4c69680991dfd2f4e26e83a71bae04dc65f839300863e6c09b8cbf03a203946fd83a71bae04dc65f84dd00860e4c5fc8bfd1e2e383403e81f300f23824278835b1c1e3b241d883b917a600ac057819897a70e9c6eb8137197e1374021839303e638240008bf917fa3c5c96e8bd323360052707c0bb01720664560850107e62f4c96e4e098a8207641ba81a1017601b26f2d1b11d8e1d9c9164d87829e360c2ef8094826f04dc83a8d2d1a1a41f209bc0ed09ee04dc9568d2c826f0e9c6eb8de51bf60f3c3f58ed1238e04dc6c383e5231d37963f69025241a34b41d38dd707a6471c8fc812f1b0d2c1637b85ee93b30f843f58b0489bb13746fd83a71bae107c7cc8d2d074e375c6f283df09ee0fe44ec8119212a026488949d99bca0f7c26e8dfb09ee1fac3f191bf0fe61e4c3eb8ed1074e375c7cc8d2d07a63fb4204837122260e5c704803d13b20df47ed8015084e4544707814507ee134460b8eaf26f6361a889c3a71bae3e6469683d306e213746fd947b250d3fb68898fed197d46fe2358471002a4e6c6c351138fde1f943b087eb0fae13dc26e8dfb1bca0e9c6eb80ed18061174029857720d615047044fed8fd63b4426e8dfb1bca3e646968c171b0e02648d544dd9bca3e6469683df09d20fe43f58ed1007a13740488015028a486c6f283df09d20fe43f587d7094e00f4768927909ba00543f683591b0e119c3d985a10bd21ec47074f999bca0f7c7cc8fed241232fa7f6c3df09ee0fe43f687eb204a3b443eb80790002276400a8fed011a05146618dfb17a6469c7074fed982e361a083c07900fa119c00187b303ce041a7ccc3a71bae2ff45fc8f99197e3c5e08c835b1fda2f9c8a08f1720d6107c8a7807320be031419a904920dd3e66a4f8de4874f3e6488983a71a5945f610b9278a2431f5ca2a51139f3232fc8898a3d1b0d444e27b812f24a61fac7688f99197e00d48fa90bf028a42c67db80149f333e640748d2c9f333e6483ed4a71bf53e666f487ed0fd63b443c18f99002a0f941778e650002361c0489047814604bc23b814502213fb60518be69f332c343f58ed101d234b404c90bf00020bbc7828dfa9c0b051490c4e03807a1bec1fb8e018bea17bc108854d222537de1f284dc9b070fbc768877f001a42fa694c12307e2051c83e876724160004001917a97a7360c23b8d2907ee11f40008e01228213a40e883e524a61fb43f5808d204a3b440a2807d24f24de40f982111d5e13342838df717a5380605184770002380408c9071171e05141f290b09b07360c694847d1b0e3604700c09d1ba6410a6fbc2370b660d2c15e4dd3a04a499a6c1c09d000600041f2917a9a5300c400180010b56414c09484ed237e45ec6bd809d07f22f4e1fb87eb011a3b440a2809326f2084475785f4802b3e647028fed1ba600548298e02802b00547008609013900566c18df71fda374c04e8bd31a52005488f8e031e1704a48238de89bc315342f84d83813a13dc785809d224237845e98d2924a61fac76891cf028a330c08d8d829e173fb46e9809d17a634a492987ed204a01f420f8edb1e15448600a8fed2316374a7f6c09d1fda3e647028bd31a5218243068e03029616ac1f291211bee1b4487e8bb30a2e07cc5725121813a2f4c4638d28a13f1d9c3b587d70f9e129c2b683689fdb2f4c0658d289f3302745e98d29002a)) (q (ReplayFast.packedGroup 6 0x2dc4684a2d90fa015a515c3f10b464762502d29f1ba9278651f89e0852f0edc14b46299ff60272250cf050462478221fc1cd0b3d015e131829f00ae03d2087d413026d015e087810b229e02bc05b82e501762f9451f8057155210fc1188a04887f0b94085810f229e02dc5f280bb015e28fc02b8aa914563e740e884a1087d1676a15838907ea3c42250c1d1015e02dc2a58a2d0c524fac11c81b30ea9015e14f84a103a202bc1249461156a167c2ce8531144a11b411c805720de0eec1d987bb260a127c25287410d262b2e268850489431a14997874309412ad60e89461049208c40cb8a610b3e0d2c3424a2b853e042c087914f016e0b9489f80f5190628ac554caa9228a3462554c11b024e3612515c201015e02dc0e88a2b145a08e476e832d03664a6c5d9821e945b015c469906e94570744100843fa64e43b41158ab51552078c54e410f815e02dc172810b0176043c92e929b13c20cc41968adb22a62f9488d8a2d159610fc100823900ae141c3c088d320de174491290e90dc6133431885af1d6617d45418ea51ace36fc74885a91a511e0629d859e887f042c05b929b17ca28b488d8adb06620b9421f878114552b2e1ad8375032e47548374a2b9456390c0cb859e8f031b943c0443f8dca042c05b929b17ca28b488d8adb06620b9421f87818a0e1e0221fc6e522362f940a5843f03e6065c2cf8e9d1eba35ca515c6e514562b2c569cad3203e04da569c6ad0d5638c2565cadd0e262b82515c6e5029638d47238beb1a811e063c087210e222b523c0cadd0e4e2b4a1c2ca2b1b0a047c6fc410f853e043c0e880f4821f0d2c14f80af016e0b9408580e5070a19d4339946118ce03d45f2942b021e2ebc61d84ed17ae456c0018780870b0e141248f0903060d2c05b915314c2015c4699308951b3d04a214385853e0d2c05780b7021618ac07a8099070928ae095811d1b7118ae855838485cb15ac98b82e48a17258c468443f958e2ad416b8a9c870b043c4a542e5887e0e1456d822b05ca098c285829f2541142e05b856b017649bc5468f610a16152c1ad837105d60ec41db86910bea158a21fc26305ca0e1456d856b053e10fc315926f1f3a3cca315c3850462478451542e5870a2b6c14f82e5087f4a847b042e595b60e14118862b07aa2b2c29a80b704c602bc115856b01760924339846d094a1b4494d827d05ca10fc2b14acb8ad612140cd90dd1e2118ae1c28adb053e02dc950926f151a18ac7b04a8d92c64c6a315c53504c602bc115856b01760924172843f13ba158a21fc55f0b560fd434885f485cb19cc29a822b04621e1c78e85ab04fa4a6c5bf8ebd087e0b94203863b0d7e1bdc3154a3f865e2c0a515c0610135288e54685771585288602e80f48d2319c419893e4870b1a4456d82391596065c51083848d230e1456d8a2514450e1656d8385144a1a442424a25865a19cc0da93e48d230e1456d856b053e0924512867316323bd21c2c10b147e0e143488a2a9607043c0ab4a2d865e27844a5469183c628b21c2cadb1596062c0cb869113be49bc24282eb261201741c2804895972b6c5654af98ada15e45a44adb83a2454a565c5170ad602ec14f824915962b6c5808af906b63fac1d883b716062d1433982eb28da159a5a2c51709092c0e1c980f49603018475e4af995b62b2c28b856b15f2062c24286a1261201741c2839c8d43145c2bc86a095f3145c0cd818315f24a6c140875495ff047468d4afb83ee348257cc51704923c24339848495b7145c9374acb8a2e008405b8acb033608c410084850ce602dc1e583c907720f042b580bb053e09241318963093e12943a0929b0dc209f4317946d0ac52b2e471857d118125265a385731689251e56d85711525043e84e810e85d706c417546a1922e15ec4ef448595fe2c0c5808b5885d706dc984410b86560a7c12480b715960af4313810b20923fa20d5c5ff1d35043608681ab0aea2d120d5caf9021b15b42bd8afa82174324798829f06560af479580b715963c5408589dd0492189c62b86a10c5e3abc40b810d035602ec98481b907760ecc25285f527660a7c1d983bb0492315c94d80bb0bea158493e93b7128e066c2c1815d0e8a12a425f93b527760bac31f8949088a2672175c9bb13e224e44a884850bce0bac6fe49478e8a092462b819702ba12a425f93b52776251c4dd89f113be254424285e70b7a3a7a4a3c63f1292111448589bf277e251a4a4c9cb129224349dfc2990de94ede62b85870b0203d40cd823114c1432614f832b057a3cac3508eaf102e02dc565810d253606ac79880bb0456088c0d9930902ba0eec1d985d521921d0c25f93b5276e4eee4de89c9088a27ba9dbc895276e24b417585c1026d4ede2228882a76b236c46b844511c9475602b823897d707ec3598aa6972307ec3598c12959f2b3c5d4812b17212b3e094812717d52b2e1958acb20e23c52565c3bd07864752544c32b05792a0e5418a89159612dc56a4a89896612c45674a83950a2a0c2578a88a76715ac2b046e9870610f20d5c1830dd106a614f8249050e06ac0d49308a75b3eac941539b86ae46e27ebc1471d064e72034cfd700d14e5e0a784db08c247025eec14f08c20f94278877510122f7404a537b802a4d2e177931d80023e6297bc8050f2605d2973c40f25ce47aa2dcc5b923e1) (q (ReplayFast.packedGroup 6 0x312566c3c722d245fa565c4fd23612b26023855f07152b1628b90fc95730d3c3a34ab58b563f3a559c54723ba3b6a2a1c3d1227a375c2a14a91854e2112543c5ab0a022dfc2834a838e6248ca341c2a50d0529a615287430f49298e1a993150656044a520c3392731285e32b88529423038459f494981a2015a3d5c80f0f550bfe17f900e8d371a6c7a685d491eb44fc1eb85471db6107424d8bc091e7077c97748bf8182030c12f8142907f05148b54639892a1092316c493084903f607e803310b62ff45bb862d17422e2c100883e8c5b216c13c862504da18e413d8249049e18b407a93b8907f00bc13c93a726de06ec41f488f840e43a231bc1d3034103f62db888f04f218dc31281ff01fa152c9b7488f8066023c5d0485b90b6223c9608bfc911f00cc04788bf1741216e5c9827991ea09360198633049a312496094a103a24ebc5fe81f303fa145c04e85a7025a1acc42d424d86b6189413c826d049a09241278f9d083e23cc835918b072e0314030805d24e21a1c627888f015923d6125803316ee23d44a4914f189125268b1863291eb00cc3198075013609dc13d8bcb02ae051c1258a170c662eac5fe81f90562504450848938ae62692447c88f0ae6224a319c033174218cc617835911ea09e413d80490132467c1f58eff17fa080c04e93cf17964e544a446338c6607cc7c88a4114c602740fb8a1317f9290650a8b7704ee09b413d824b1796055c0a3813b01ea29a404e46338c6625263168c488c670f4c31986250496092423e894901123e4409d809d1426517437382331615252623e86330c4a09dc13d8203040e1b9c5208081013a2ff423f812b0d662f2c0ab8948948318cc23e86250dce0f4c125809d17fa1acc52082b125ea2f2a51bc7eb24a928b60198c2e944b136c62d488b8f3a210c4454a239d9649e2510ced124f1281e51b82c714811da61c890a9076e16cc1b8902107fa413a2a1c5430ed1278601a927e92ff1a943dd4973852e384a4b1d1111a6d253e19887068d3b1a747744949828e2a1a4a3c673019e1214633493da8a20ae48874937828e0232473c32f02ad015e12f805687930ee41e484a4838f071c31348d59e6a23540948d1891ab047c79a48d189e23a42460c44f112920ae46888d300551d563aa894715b11d563aa8a8f0ade2a423aac5770afa2b5a374c5e724851a5e2de882b0c1d017e02f80f48c574c3442b44cb8afe222a250ca23158911ee57c8948870b0f642e742e5926e04da0d9c1b3025604da0d9c137023a36ea0d7c1850c7506a60d4812b023a36420d4cdd1023e35ea085c3b1076a1332057d01d0029019619681b327c9015e057911b053e02ec0d780b704c6128402b80f514420184032886308f64c22057c29f017606bc05b8263094202bc02b82e501ea012c030806500ba0e140d4810b0e8211ec01588c111ce0a641d48f41038511ee05d818b03061d5433a8a06821706a414f80bb035e02dc13184a100ae03d402e810b015e28fc03282e5049218ac984906f03061a44784867509962a0c23d462b91aa113c46e41a980ae0a7c07a806500ba0e1405d81af016e098c25081a90c550e16124866f262e1634784858703060e14313462b853e098c25082491592238c56893090886060c56686751e1106a602b829f01ea01740328061069602bc05b81af05ca042c3a1874111c62ae456e930920de062c55281a905ae033c5fa44a191ae4c1446d8445088623945ea88de88f7033c6384385844606e2175c2eb0196389471b8df71c310bae6aa8d671bee35220d7c47b05d60b940d784a1070906be17582e5155106a614f93e5035206bc11c46278306066a175c1d300ae1a5c331818f0b1a14ec17582810c4e19c431586e90dce1d1494d46e9853e074c34b818f05d618ac05786e90232015c05d893d144241ba49ec3b30786127a315c2810dd2046402b80bb053e03d4510929b17ca4c243a08acf07660f0c25242eb83a61a5c3318531031e0bac374811900ae02ec124862b08da24f411c832d27ca06cc98483b30f7612943608ab2927b0a7c9508056926f2f9c57f462b853e074c02b92a1015e0bac08c810b04720cb4315469785d6092406786970b2e066c88d81831e111a5e1758057144a2c0411c451586b60e6a175c2eb07661452175c231023202ec175847b010e252c25283c30a2b1ba402b829f1442062c984447b8232042c05789e085d70464085865f040202bc175914f022a11ec37342eb823208c4855818b126e08040cb865f045a1ba417280bb04922aa44a580cf093e027c1e1869708da1b8428a82eb1e1124de3748057053e28843a0930924ba4a6c495c3bb07864c141988aca8dd3046402b82e5021602ec00f83c100e201cc1dc83c9126e06444958a3f12c62aa4252865f23be1d040cb8201253614142cb86e10662134431886e892570f241dc807300e2046405d892a926f0f241dc807300e2046405d8937094a252a49bc29f0176015c1e483b900e601c449b80f50e8201945594937823224ae24f894a80af0b9408580bb00ae0f0400b807100e60ee41e483cb016e28b4119823104562ad44b18aa9094a127ca30865f23be1d043c0929b0dc209f419886310bea24f481683891d6612a449b892b0c86250c9df8906925725cc495871305aa052a49bc97f129e078c49b4ab580ae) (ReplayFast.packedGroup 6 0xfe43f58ed105be473c60b8e3d028a366c1278cc30a0d3c064d58449133d3bde00e8ef71e0201b2886cc052262443468f5131980a44c46ad84f7180a356c9eb8762a26330146b284ed07860eec16f8d6d1ab6141c127510d9ab63ffe7ff929299c307f467050238ad60d841ad910d122a15ec2bf89db204627a2894c03d22611dce0168772a21b0d841ad85730aea15b448b9023122541e62b98575122d408e32a89109d1f06b42b44e719122178444d4ce1829630141ad835d19c200cc7478d4f1c3e049c4639149011e145c7384e8f99c230140f9814b06b63a3c6a081271a613a3e60283c506b60eec74782011aee17fc6bc93110fd6454c9294e8f824e2aba738c3c506c2008c1dd835d188e39c48868e5e99c330146ad835b1c5608040744c05876607fc045813b029630146708e8d06ba3a3c04c81ff06b607dc9cc4e8f876620ca670cf0719c2301404c8ced005e0d74103820f18c2318c72a83c507660d8401183bb0ba6175428b865b20461b8c3498e0106d23a3c97587ca9d2f256c169896e9b53244c2bf89de99c30d6c7158c0586b636a489f919f040e301466991e1025e38d48fc8d9a980b36a48cf835d07ca3014670802f1d2e1f2c3ea87cf1da21d943f79078980b0f946d4919f040e44fc6028e97005e47840978cf719622fb496f4c05807a3e641e183bb0f961f543e78adb1da21d943f78cff239e249c0b38c049d2f36a410383c50766437a6d4c3b306b620cc8e380991b5204f409793a69b530ecc8e38833013207fc1ae91291d2e04bc68683e517da36a49038cb0a2530ecc8e44e9786ba0f0c01483bb1d42397c67b803d005e18247cc8e9d1d2e074c56d912903354e9e7238cd31c6a23c46cd5399873624a2492c92505920b3449d4925924a0b5c4cc533ba6762494167895aa6770b24163891ea637265c453844d13194c6643a82c710ed4bfe98887eaa5e34c444fe4c87878a0eec64352ef92524ace0fa8bc1029515c688190cb0ae24522557caaf24912f061e283b3040a2f02950c29920694a561ad835d00964a52643cb4f190d4a7e1ad835d252b0e6c43f527f86ba0d6c1cc527186b64da2932c99912d60b1c4c1525d9342110c2289227933e4c1445451fb936626ec8f9c35f06ba115422488ab1fca26c28eec65b0a9523064608884a3b347544e38447116d47562228453115946c6388899897df02645f7517581e2435a8a9c4f7227b356c0748e2a8317062c0154bf180862fc2424c4d31aa20f9489e8d5d0bfe358c91f83f70df6351401e8763124e051470087eb078e1f5c424513da27a358c2ff8d50a28f3b448a2c21724ed44f691f82df1a89449e03984712939188e3119318a24302ac8a343e789c20f9a888c49d017a128a887c53b0a8e34ec28b8d55221e357c20783650f9e1fbc686510f87ca37a43f687eb0f9a3b441b4800123de02449eb8d18849f4bfc92940ab849e02ac96550ed9e6a3c742f750cf8ce619bc7b050c9a19e0da2854c73f0d05429623992caa13b11d49654a1f943e15fc52845678cf213e45a1450f86c2143a288c5650ace144438083f70be92446100854a8ac709f437e8562901f010c0db85648cf708745bf45c3872242a2133c509103a1f84133867a8afb1a4c32987310dc1120639084808a53170c323857d11c2210441d880f0ff214a430b89109e8b3d14806504b8d321b9a81dd009004a417a81ad3b10385029e039803f014d402e0fc900b20951f7e95987de95e30a641478af0a05b0a8c1968a41050e035c26848538e86214a3d5c2530f563ad212ac7a704a9120624086baa03f1c8c1a348298ada20a280ed12709750bfe2e590348213042419a82fea01f15e40ad500d863a0d1a414c5e3126220a4308405f81a6017a7bdc1a503813d768a5838e851b0a3499d4f4d804e02fa0dac673036a0a1a79ac5ef036a17d257bcaf70aea2d02799c3d122413cc6289856506c200aa76ec46107ca13c45ee92650bbe1774408c095102212ea765c31d03460a448ba4eb38b5617ba721c145028e330c6d24b5f88321084806452d8d7e173a295c52b0c2a14b21e4c3c9194925ce36e8972960f41ac567907e88df11bc34a84a4879304645838127193e0f240748e4319410f261f2807501362d845af86dd079232847598ecb08124a52765c3d5094a11ac0ac8ca9029e28621e4c6dd083e0f2481d4eb396c22d7c1b18eb3074525ce7098acd12e53ace567820b0a76476a721cb6116be41ac20f83cf159e41fc29b86c908de12920d7c6c70db23b6c2a3841b035e27321c3c6750ce60e1a6dfc1f31f4d31c62ae93c898b709cc137815c8b8f171c2e483cc94df0f3c20f8a6e989f11ac27e8bc50939312630680ca985f0ecc1e285d2939b082c4e64beb82764bc2582c3c506c20d7c1dd853f0b062c1431d4bc1978217525f3c65d08492f5635f86cb0f752f2e2a7899497831b1c36c87ba975704bc89f4b77826a2d661018f909693068ca2145eb834e17ac33d4b4787ca02445a2d1f31a191ece7e387b3244e122a59fc3e505de47ac00091fa960311dc0884aff89ae11847bd406f83a243b403780b703312be61fb87cb214a2b6a511c5a307ca07e410b884b000a000451191ae95c3010c1ca806c95bb11c405191ac95b71f2c3e792690fde134c4934acf814a2b3a56bc431071d2b3e09f825f0832)))) (q (q (ReplayFast.packedGroup 6 0x20d238fc65708491c6e116836106b61c6c32a91050a951c6e014911b033a3bf44d6443f860e08b4372830d061e00a4329819f06c20d6c2a5858f26650c1e07f822d049e233c183843f11ca1c7c392871b11d223ac32986930dbd1c7e21f88e50e3e446c464471f91be009c12880bf087e239407f88cf049e477c39188e8887f0c1c07f88cf049e1cac28388de860f03fc467824f060e1ca4472430781fe233c12783070e5a237a183c0ff119e0c1c8ef889f0926235c1e183b306be0d74a238273087a111c46d4307849e0f0c1d9802711d2129438f88e5142e44da111c029054a43c20eed0410b2d03fe07f913d045a093c1ad83050fd20d240ee82a504460d4a0eec0ff049e08b41ad83050fd20d2489e81dd04470c1c17941dd849e08b41ad83050fd20eec1e28b4f172603fc89e801d06ba0d4c94d827303ba239c118822300ce17d434986e10cb60e6c21f48e7a27a093c116835b060a1fa407f82f306930c0c77640ff845a093c1ad80ff053a0c143f4825f06a50bce0e9933281ff093c07f8bc1227a0d2417947e9878a0eec1aac32d28d50d2601481dd03310bce116835b049e0c1407f923907760f141798349206e17d40f1833106a60bd44c0871d13050d261158b9881ff03fc152802722ad0c16182860b0bfa38a2182ce270c0a391207fca17054a0bcc1e183b301fe127409f8353262a24aa07fc3c305e60a941a480ff01a6239a07fc3c305e60a941a48a63060a0bd41798119068203fa0f3c5bd126503fe072822d049e141c1ad8e8906aa0d744ea897711ee24bc2e08e1b1c4e365c1ef81e701fe05ec3c987e894c7093c1ad835306623a2428389d50e22275a1a4c12f026204cc1a9931506564daa179c3491e9a0a8c1e18a63004e04541798111227a00a47f481df03310d267a6824f06c20d7c01380c5142e0d2421092610e3a1c446bc89f0a4c3093c1b0835f13de1c4c4f98d7986623c8c94d81fd062d0d26922824f1e9a009c0628a171af20d6c4a58efb06920b0c5e08316a48b0ecc0438231011548e649d91538e3a24e2261c4c3130944f6116824f06b636a66d486070c1638926d4ce3f0c1a389a57dd2e103f22bea350c6a11b5144c61ad801d06ba4d649b4426580960e6a0e1c09d0562363a0dfc1c304ca06fa886c9890b1a30aa882c58d1359432601380c2a18711144e0462d8cba18b282dc53b078a0ecc2e75023889a228225ec4bd08713f664f4857913b53aae33886930f75311e0f18980980f0d6c1ae8bcb80c60e7251fc35b06ba30242a78c2885ef27bc170899685ab0d6c1ae8dcd0a9e3762116cc4705ee3aac16a83c5076608b488242d586ba0d842b0824f06b609b413b8be1180e306c6138353068a2f2a116c3c50766093c6238eab045a17547ec82f706be4b2c51f82d49fb30d6c60e860118510b56623824f1d5608b416a8c45805220bc797819885ab0f141d9824f188e3aac11685d50d320d741b0856105ee0f0c1ad8027188a30b48118fd913e2261c2b98dd51c820b5416792450bc623ac4b6811712ae0ce491c4fd98e263f644c0822703c62542811c9e90e2627b27ecc35b0e26178448b85751c8108b61ae83610ac20d6c48885cb0caa30ac7ec822d206e408c10b8e40a06f254438e89529f9b1c9c4cb4eab988e3f347554fd9878a0ecc2ea822318553f361e283b325313aae1ad835d188e0bdc5c983bb078a2d3c7558fcd147e43b27e6c3b3220d3aae12783c5076617546158bc184622e6251fc3c507660d8401183bb22161a4c7a142f7988e093c1e2835b07762f0460e82f70e2b2d3c61442f786b60d7460486710cde0a1433983c30776009c2a789e913da1c3c38a86ed13d6265460c82f7061228fc7d94bc186b62e4c5e04e8989e613ec71040fb878a0f0c15280fb06a5341668289d30e3a27526bcc8e90e3a2392682c7210e4e27ba670c9a10e4226b2643c4d31f0532063498c2c988b24fc3898938985b30b438c872913e130b64cd8713132d30ae60289990e3a265a602c7290e4627ba5dec72913a52e6644a871d112d093e1e283b306c20d6c01183bb180a33841278c451f9a2ef46158c2d1a82334c72385d5221638d45cc8e2a977b093c7e68bbd190e31125decbbd078a33841d990c2977b093c6028c81193a00bc6b98fcd1aee2efc5de835d188a33841e283b306be0eec2e985d50a2e4b2c34990ed219235e2640c24f1f9a31146408c879d1a481c6844c8181fa32047ec824f19c224a40188c45078a0ecc2e9851706d21f2c3eb8c8726a6180c6764c819f9a31141278ce1078a0ecc1b0802307763a246828c811d562e642ea910b1d393f661ae824f24c1321e64392b29f9b3f64622824f06b640dc7e68cd2a06f023c7eccce1180a0d6c0148d411fb2145c290905b1ae53f661ad8c051a82093c64e802f06d21f543b2835b180a3504622824f193a00bc81b4c45980a0d6c1ae8c451a9d311e1e283b324f9093e1ae824f180a353c1ad8c459c3e00c46238c4519c20f141d9836100460eec72a80e905de37a472f87ed22163e9a77bc4271fb138f63c187a1260d31861588104849f3384602835b06ba44341278e3d18c63184065913d0ad60e649774e3d849e44341ad835d019615ac1cc8ef713560f7c018929309ee1fb43f58f890f9a1f5c22283690ade0dea127c35b07860eec71583df09ee) (ReplayFast.packedGroup 6 0x3cc42f74a9b9ea222ba531c5731271284e1b0835f0492523a47ac8f51d2d26ce33786710e8d26c64ef88b3089a270a457cfd9112f15b42b989de8b1f163c44b489f86c20d74747458b835a162c2b24451a3f6227c229845113a5227e457889f116d24ce4d888ad126622aa4d8c9b11266112c4d949b1938211444d8497f92c225364bf894d138211544e3497f915e22dc22488ac92c30f0c1af83bb06ba10e421e80df099911061af835d01be1102149c29b0526265a4adc64b0c7e25a24a6c44d0896274a499c447088622ba430c029003a009c43d888502e22182187c30f01f6266212ac0fb04aa27ca44bc3c507660d841ad8655032617542a541e7912e079c49d48978b8216fc4f1426984d2225c0ef929e912f49c40e8826990da225c4a68895075215fc41c8f7104d24a5447b426981f61c341b0835d04d2068c0d2893310e6224444d8eb90bb648da4a6d131253e15ac436801d009601ac2c68587111a224432385bd128f47f40df493386c20d740d181a510e63aec44842d381f61c344d5897112ba0b4c0ad48f7853223da497c5e313d924ae2f0894c91eb0b74166895891cb0a4447287c511be23d44c088f783823d041d448df8522237a47ac29104d2069480f82cd12f923ae4cb899511cf0a641d481a51e91239641e8799075207040d289e891bf0c6c166901e8d2f15ac07d870d06c20d7475c85810bb6268c34b86f091b70c6c166834691af240416e8904919f0c9c8f4458984f61622261c331098508b6269822c913f113c8f94651814245d2296c5af0a59094e3288252913315fc5a4487f942623d2429c66f128d1a76338869c8b3b010c2ce481b85c22c7a153c03106d1017e153805e8fd30f4490147ab81fa2e4a3d2c65321511c961fa8ac881f71a9c07d40cd805a033238fc3eb1c0514361f9850c8e3707dca24470f87ea50ba382c3b717911a161da8f648b1309cca14432b872e3822183c11f23a10c0627e8bc4851704ac9b9422386c20d742c440fb849e03ec682824f0e3a03ec44a824f01f60c1c81b825504461c6c1e283b30462454c2ea85c105160c04623430781f61c6c115889486030cc434f82c305ea0c1a145ceaf026e0b5c4c042238e3a27c207dc71b054a19bc12a836106ba088c07d835304ee09f4198832b0fd21eec88d896d130e15a431e865505a626bc77e828a84471c6c1808efd04450a2e48d89ed13ce25b42de828b0f550c0638d830102764912180c71b06021a14382809b10fd1c1600e806d00d6214c88d82310caa0682342c23310fd0c061278ce101fe1c6c152824f04aa1c3c07e83310cde0f141e1835f07760d741808f031fca1a142c3861f129e1c1426485f301a62c62180c71b054a1e9412782550e1e0cc41a980270e3e1c9418080c08e4b1c844b0471f84a2432238dc71b061e1c7c4ad864b131249fc77e858d0ad6161c4828993132a0a2c0d285bd0a121e5a38fd11b0e351c3e39089d6892b069c4394255849e095424a45fd88a622e2261c3c507860a04195897e892b1c4c38889ee84ab093c24a84c3087e17f488d870f12d619447818bd904aa26b2387c711049d095677e858704a917f638889bc84ab093c38889e312d624644f5828b0bc220d412a881a89871c4438b89d4892b0c3c8d8824e861f0d041278c2b0e4a0c3c4d6858d24fd0c3e392824f13c60c3c21f89bd0c9a26b493f8efd0ad6161c48c89eb0522069428481bd0f2e17f43ca443f804e285c3d28f7d04c30d6c1af84950e3d08b6464870e81ff08b407f82610232009c0628a17017d0c3e391872d13a908b688d80ff849e03fc1168c2a860f0f0c013811509860442116c22d060e03fc12782490cbe3aac616430784c2046407f824f004e0d7406280bf22b20c1c2498729131a11244c7430784c2046401380c505f719741ad835f084908b6130811901fe093c0138997119e0c1c24980c504c203fc4cb822d061e197c34c82fb0dc10c3e08c83c307660d6c013811513020b2c12f8d7b238e046c690430786b60d7c5f3822d049e098407f8997119e04640138c2d113248ea130c261049e1ca41878261087e0c1c127889f092e233e39689d2913f0c3c44f471b9856093a123c36106b6091a187c30f04c210fc183822d049e1c6c24b857d11931cb438c89d68e37098438d824e861f0984127830f0e371c8c38d489f913e093a395c72d17790c3e337843f06c20d7c364826d1dc50bce22988a684c30c1c014826105e61cac186830f033d0bce179872b81fe09841278c2b0e56446c464472b80524c82179c43f060e03fc116824f092e263c38b8727133615f44cb4261887e0c1c07f822d049e098417984970cb61b844c786930e1f1c5c4cd42f381fe08b4127836106b630ac32a872a84c307f4183843f027203fc116824f06c20d6c179870f04c21cae886854a8e1f266412780290626066479789970e1e3b0c4cd42f386c20d6c54d830d05e510fe18380ff045a093c014843f119e2664372830d061e06640cf865b1e5e1caa467c24f0d4e03fc615824f045a0d6c56986a7223603fc01488c903fa31140cf48c9849e00a488689890b26067221fc725087d227e07f8c2a897b0d7c1ae84bc8e4b1c8c127443f860e03fc116824f005210fc39286e5061a0c3c0cf865b0e57320436f4725887e3014127443f887e1c6a2fec8190bfa)) (q (ReplayFast.packedGroup 6 0x197c31d8281102d0bf62b789710d320b144d783c5005200741dd802705b60b644158929092e0bf417f85f5128a268c44f85eb134d15be16382c912ba0644494434786421c4c1a3443f84a60aa44d58529087e1c34399873b135a262431f82950cce210c79b8221045e08a4494894505c24032294c36106ba15ac2b98f51134d10fe110824f0e520b8e119898885530aa44d7873701f615bc4d642a984a60aa417189ad0e7a3b8a171c2530446269c2f086a701f61c442c78743134626242de8647064248dc42a87e71d69094e4848253135610fc4d680fb0e1a1d0c39b8989135e0a4419082e3177a269c2f08575034a18ac91b42e384a626ac21f89ad01f61d0c4c48737135e0c84346890905221c34171901f0f823dc47a986f1128a178434b89a685c7242421f89ad04a626ac07d874313121cdc4d7868d064214a44ae856b0e1a134c11083c5005200741dd802706ba0b841718ad3125220ac0cb8081134616642de86970bea25142f388cf1aea4fc473745298522192c16e8f2d203d10fe12989ab004e477c39e843f2816030a129c909005219dc129859f134614a44d68617049e1ca43898989135e0cc41a4819c8c2f1c3439988e1135e2ef441c8835134d14a64d1857f078a0ecc35380fb0e3a0ea42de85cf10863cdc30b873b13121af429488df12ba24a44b882f91d5d185e4d78bbd1592269c2f08ea884a7094c12780fb0e2626b44d7865b01fa3aaa129c90904a626243a0873b135a26bc1d488391ee23d4c4a2822b0441094e3868909053215fc1b0835f01fa094c4d6865b0e6626bc190861310863cdc1a3862517aa18ec36082c50cb6185c4ae8197209624a416489708c4b0f141dd8673169e518463f85e1134d185e162865b058e0b644b889290b96412a309c6670c8618b44ce425386820a6433b836106be1a9c1d489b30e8e20ec42187a71e6e237c4b8869f1e46284c330895d133a0b74129458b86b60d7c3308638892b1114229922684d315ac1b0835d0c4a196c54d88f484430884127888b04d221ec24a8729112a15be3298eab04da4c0a24dc36106ba162a24ac221049e222c43d87191135088624d888b04d20f141b0835f07761c3439e8733178208842a685ef0dd20a5424a82490cbe185c44d8e710642184c1a387a90c761a2c34c86f110ee215c164883d10e215bc61547a998fe074c84b81970b2d185e2a69079032a22ba309c7c11ee21f1441e8bc106421ba414a82210e1a199c30985e10de1125624d82690e66226c37482210e1a1ea443a849510ae20f42b991a8892b2f0419086e9052a08842a6849b04d21ccc3868e7110ee15cc37891a920fa185c41c82d9103221c42a882fd09291ea65e086e90e1a21d4163882d0f8a1ea491446e9893609a439e88948443126c134873d04422252259c2490cbe18ea110c8610966224437482211782126c13487330e1a226c43a886d064246a4458884105b24c643cd887105fa226443942218dd22f0424d82690e661c341e283bb113e16142fa822110ea223443882d9201d1ba624d82690e662f04339865f06c20d7c124863b0d322304345870d06ba219441c8f7111361ba4378920910e5219613486730cbe0d841af82490c761b045e082950e1a0d6c33386431df62202259c49b04d21ccc2594861893609a4399856b09672ef4448449b911621ec014801d004e2214497886104d2219424d888106c20d7c12786cd0d82320443a84b3058e21dc125863b0cea19bc5e28882896709a443086c10d9a1b541ad84b290cb218413483c307660d6c432849f0cba222412786d50d82320443a82db096712cc07e8be099c30b644914c8184d2218436086cd06c20d7c124863b0cea19bc4a683c3076602dc7a34c478d26194c8754c4592c20bec4994c2b832e2232602c36106ba1ba437889410bb6178475c896697b30b1c416809d026e1f042ff92ce9193261c164893e91830c8418d89868e571cac7e6898e911324bc444422d845a23244c7444f88a247ec982844f2185218644588c110c12f06445887a8adf19042b78666925f222c396887a896700a4013801d110a09a41e1836106be0eec755863b11363ec42598014918309a4014801d004e221498282fb1106110c440488b87662f0404388c104d20f141e1836106b600a41af801d0776009c49787350e820d3c3d58881110a226c432865d09662f6431d8673169e3ec44454bd98786009c34c86c1022a252a497c26901fe03f45ec865d1d5624ba5f3c7170e26274a316c35b06be18b25ecc8c111012f2632e8eaa978309a4460835b06be220432e849b084923d61b0835f11ea1a843398bbd0cb63ca24ebc7130e4e275a5dec36106ba2b242b048c184d20d84014835f003a009c460824f177a19c43498bc9110a2f04393863b0ca622525e4c269177a3c3444188c10d2619c41b0835f178218ec3298bc5888a22525e0c0fd01fd2ef6460892f849e09a444d8713265e2252460c2690052007401387410e7e2302445ce7118ed12ce5de84b28aef179c49741c1853206942bb888b03812ef625484af0882220a41ac8190bc220d25ccc35b06be19942124b498b7a26f258fc9df138626c422280bb136d2b4e1e283b30b9e065c2ea48d791ae246247ad079122a15fc4f4486b91ea4992259c4b310d52b261e28023003a0eec013835d1e6a) (q (ReplayFast.packedGroup 6 0x29a40b7835b06ba08841cd80630bd618ac07d895b0e1a1cec0d1896d114a24044b4868d0996113441c895f1ee23154602832911dd068e07b82f514d205bc1ad835d04420e641cd804b00c618ac07d873b0ad60a34173822b0462247449c88fd034623da146c0fb0e1a256c2f5865513e222dc346828d0eb2213c35b86b90b7a11f414a89de8cab03ec386835b06ba0e642b5815a8c570d6c1ae822107320e6c031856b0bd629a41af89ef117225ac578844d0c8a272425e843913e612a437a822b12a5185e7a9822b12a1184e12a870d0442033c3dd868b0d6a08c40f344bf939227bc22688b888a32d244db430b8b7a22ca17ac2f5061603dc2b784bf08a203ea2b7c5eb02dd0bd618580f70442009c39c80fb045608c44a9893b092e446c06282f503c6260a25fc56f13dd125e19882a50e720d4a228c73b08a1113e227822086170d6c1ae816f0732125c2b5830b044203dc12a874302de17ac1ad835d045608c430984bf09fa0e6c04c80cb1aae352c6fb8d688c2709a42b785c10bfb24b422988a28adf17f44de44bf82de0d6c1ae8221078a0eec2fa84bf254e15ac1ae80cb1ac2355c6a584c3a5da343225fc22106ba3a2c7378e9f25be3dfc55f8d750132341a24bc22101ee113e1e283b304621752220c51502dd0c2e0b782210ade114407b830a868f16342e7430b844200a401380c30cb22b4c17e82330462066a149c36106ba22bc7a886a0849f0d7c1ae844f23f611444e984431fca271a116c36106b647720dfc58d02dd03de26180f7052606fc116824e837f03dc261816f0442145403081bf0da231120dfc16f098603dc149831d04421454031865305fa4ebc31586c1037d0bf61b0835b0b1a152a179c24b0d3218aa149c0f709860a4c127932f068d0a4e11080fd02de0d6c1ae92a705250ace6568f6719e50a4e1dd84c301ee0f0c17e873f04424fb414980f702de0f0c013809b00c20acc08b844112990ace11080610e7e0c240a186c10d9a0acc3dd429382de009c14985eb05e619bc05f82a90d82446a179c0f702de17ac261897e856719d44a6429382de08841ad835d098e03dc2618c44837f018462240f782de009c2f5862d018208840b78613281603dc0408497061604640df8741032218b432f82490d4e0f0c1ae81970d420acc5ea904b26d61404350927f0b2e153438685eb09a60d6c1ae84bf0736032c02582f324a635446ab8b1f081e149414942f386ba1fb43f58fc70fae4ce430b42b390a6033c6288c3b1efe2eba0dfc613281603dc2618221049e08c461640f7804e03dc0b785eb0c5a030207bc61302de17ac05e932b0e821cf4179932b0e7a1c34309865f017a125c110830d023205bc2f584c306b60d7432a904b0dce1a2c1cc839b0a0215ac03184a90096230411083c306ba02640a1936b01ee30340df88570f6e1bcc4c388c9056506fe3cc81bf122e47544854655849205bc11083c507660d6c1ae85d30a2e452429d8195073a23d404c910e8c27184c24b816f0bd6009c17d80c2852722ac4dd890b052640d2179c98b05e6265a31cc22106b60d741cc839b00c6165a315c66f0ca61eea312d33b12de33844ac4617894e3512309c16f0c1f009c2f580be898705bc1ad835d09862f2413d826d1ec617ac9818a970926253228ac35d0a2917ae110856f86b60d7426344c382de08841ad835d0986131e030839a898719c434982a9219112ce93f816e89630f0c1dd86f9098d120e487890d096223b2240cf3d0139091e1239332887f0ac4491427784ee130a134c26913dd0d1e5f389d713e10c76395874b049d0bfe1e183bb05fb258426342e38b3e227c2ca42a986c20d7c259429586b60d7c9ea42698b8224e2129c63f052a468433342238c7e0a547a2866682e3196c755416f84a6268415489890e5a093c11187490e96194c4d78321281e0d841af80fd17aa1b0c31d868b0d3225c45ec895d00520074013816f02e220ac05b88a884470aa412989a113121cb4127940f078a0ecc1b0802906be00740138269135a1d3407e82230b6e173c2c7865512123c8c31d829112e21a2c16688db0f861fe435b84810d76192c4ce848312ba02f441542238552094c4d089890e5a093c134874d135a0d841ad835f0446163c32a854b12123c8c2b58581052225c44d388db034a4c343e2422384d20aa412989a113121cb4127874d135a0d84014835f06ba268c2de86470446242414882e3134e3aec4a2831d0f8e25c4791865903390b8e4d189090af614240d28796844709a44d685bd0552094c4d089890e5a093c3a682210446269c2b68229128a24c42f18819104e183a134c0fd0552262412989a10e5a093c39889ab281e0d841af8eab0d86197c134895d05c646a44218f3710590aa61548221045608c44a2892927da078c4b842a9844226b4154822b128a03ec1108231069e24a40f182e39d5e25c2154c25307860eec4b084c7133e0aa44d389af134212bc1e283bb0bde178427b8e80855326bc4d08961133e12bc1e183bb098e26b41e283b305522ef42c089a30b9e16f427b8e7e85533c044d0428f92c23c02129c253055226ac21f82e3052a0a6c14789891152257405d8057133a035c222899e85c7088417189ab135e1c4c127852906c20d7c1a087470c2620e442188191e6e0d1c162856f12e2092c34c82fd12ba) (ReplayFast.packedGroup 6 0x10342f780551169098607b80fb061e12fc39b84d305220c6c259856b07660f140df85cf0e1a0eec1ae8261137a262c4df868d064205bc2c385ef137217848f187631cdd0986223826684870a441ae88ed048630344868261121605bc2f584471141098607d84bf048624142b78261114205ac461424381ee24640df89130c8e0a4447680fb120a0c6c259830f097e19f41d983c50b9e1c341e1836106b60d7c0b787490b0e3c8c262891512062434335850904861a3c166813712f221343f083fb121631942124291863612cc07b80fb061e12fc33e83b3078a06fc2e789b307860d841ad835f00460eec1ae814508260ca43a48f23096e10e418f82911232240c241890b059a31cc2128bf9026d0c7e18f832901f6263c2b7844b114d0a46148836101ee03ec18784b3097e19f41af83290e923c8c18d89b30e1a03f43dd868b0c26185c166862b11b6191c99a462b837e05a44e7461781ee05a44ea461382d225da18fc4b301ee03ec18784bf06be0d7425b843906c219f419487491e4606fc4c689c9121a270c4ba831f05221f1a25bc0fb01ee0c3c1948749028a12cc25f867d13660f0c1af83bb06ba132413dc6f9087a09ec3dd432988260c6c25980f701f60c3c25f867d0ad60ecc1e281bf0b9e26cc386835b06be0d7439b816f0b0e17ac28a8bfd00961eec309868b065212dc21c84a909fa1bcc21288571216262c4dc879905223dea25bc0fb096e05bc2f5898d02ca22b225bc0f701f60c3c25f873707860eec0a2842709a2134c18d84b307660f140df85cf06ba05bc2c385eb0bde184c25b8e631d4e39fc2f3922b124d184e07d899b02ca22ea209c6130c2e099e07b80fb061e12fc39b84d306360ecc1e281bf0b9e0d7c1ae840f04ce10e427e8e5b1cee4eb4493426788261034207831b097e12cc2b581bf01ee03ec187870d1392270c4e586690d1a05bc35a8587109a27142f082668c2f10240a2831b096603dc07d830f097e19f41d983c5037e173c4d983c306c20d7c0138749093a3c8c08b840f18d236ec3dd86f902923a4a309c40f07f610240a2831b096603dc07d830f097e19f41d983c5037e173c4d983bb0c261cdc0b785870bd617bc5fe87bb0d16111c20988a1116a22ec45980558bc201545564613884e0c6c07b83b3078a06fc2e783c307760d7424e84c91cb610ac749431b8ade03dc25980fb061e12fc33e89b304420d6c1af83bb06ba0c6c21c843d04f6037c3dd86f90e923f0c212816f0a2a023c04c88490c26103c5a44613837e03ec4c988b302ca23e218dc613063606fc07d85bd13250c6e30980f701f60c3c25984bf0cfa06fc1b0835f0c2e0c8418d85bd13ce3c8c4bd4617837e184c18584b301ee03ec18784bf0cfa15ac4d981bf0e1a0f141ad835f07760d7407e87bb0d1616f44e1844b088e05bc4e789b706ca161c39b84250f9e276c2f789e709fa1fbc8f1881507f1184e07b80fb097e266445c89c90896111c4ea89bd02d6098447444bf837e03dc07d830f02de1d343a385eb097a26c425f85bd096606fc2cb854d0c26185c315816f01ee03ec187874d0e8e12f42f591d921a2129a315c4b30c26185c0df85970a9a05bc07b80fb061e1d3426983b3078a173c110835b06ba0004018839b0c5602646ab462b87be249c7d5837e8c2f05bc07b80fb061e1d343a384bd0bd6134c1d983c5037e173c110835d1ca233741f291d91f1202646a5461386ba05bc1ad8264897f03dc07d830f0e8e05bc3a684bd0bd612fa224ce691d4637dc74242f59cfe0b7c72841bf86c20bd4330835f037e3c8c1ad84b30ad603dc07d830f06ba05bc2f5839b0b2216342c1804b0e9a12f4224861311ca18ac48b461381f64c6a224c0f7097d06fe25980f701f60c3c0df874685eb0bd40cb82f504be0d8407b80fb061e12cc0b7858d0e8e0d7c17a86631e4611241e283b30baa26cc50986f906ba1bdc40a874d097a17ac2698517013a04dc1fc82690fda1f348ea8364889303ec07b892512de260c1708922866f0cdc12583c5005200741dd80270be606e4792870a85eb009c0b7828d8bd6030a0d1c0fb01ee21aa07dc0f705ea03ec33081a3051a00a40cf82778462088207dc0f705ea068c22480fb04ee1d1433883c307660d6c1af835d084a128c05c80fd0f761be421c894c84ef112407d81a305ea03dc1e283c307660d6c1af866f0cae1ce413b8425094604fc09980fd1fc21eea224c1a305ea03dc014844913de195c152816f136a1a1c14684558b1a0672224c0f7034627541af835d089227247f284548893068c07b844913a9115622a88b8898b0d7c1ae84c508710a361e183b304ab02f42518b9883470bd407b835f06ba29a40b785eb03462e6414689ef117211344e484bd087213f412a428d85ea29a40b781a3173211f407b866506b60d7411083990736018c2b580fb0e760a344f889170c2e215442b87f9103a184c30a864713be160c4f485e1034a1542309c0fb0e7627c4346870d0492184c35a819704d1185e30b8220851b0bd40b7835f06ba068c5cc80fb09fa10e41ad82210736018c2f5828d0c57408c486428d8c7e0bd40b7835f06ba068c5cc80fb09fa10e439d847d0cca092407b835b04420e641cd804b00c615ac2f582990752210441d879b0ff2184c2c1828d089a3dec45a428d9ef627120d1c0f705ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c1ad899712d225442f182771bb2309c3dd82c70d322602064c1a5004603fc38694430f2a1e7440c884317be132c4a086150bc6154200ec029003a15340dc8269038206f401180ff0e1a24e447e945d123a08dc14c81a502e2178c44c834b06a224fc13b8795050e032430c41c1837a19ac2a6802301fe08841e2835b005200741dd81a303821d143a68671069e08ac11885f3037224e449d88fd123a3c241d48299034a178c75780c91072309449183230f5d070602a835b06ba099402a85eb20f209a42a6802301fe1c3411082e9032e0894118874713660ab425e83370382245c48c88d7120a088c47f41c18a9a008c07f870d05ea27bc4b5864503810bd647288ea85d306f449c893b11ce23f2171c51500a909a62a6826885ab197c755831c85230154603822084c3008c07f835b06be1974130842485132a5c127427780460f141ad83bb0e2909a631c80548487008c1ad82431c7d06f60de854d045a090e0e98596845b07cc02a835b00520d74993839c837b07cc1e283b3037a17540de822d037607cc01180ff06b60d7c35f907928ba14ec60e92ca837b08b40dd81f30052090c96a81bc84a707cc01180ff07660d841ad835f0d860c34611808b03f22e52121c24303e608b40dd945d0a9a008c07f83c506c20d6c1af83bb04a605c42f789f10bc230a43618dd884a706ec014826925aa04da121c1f3045a06eca2e824700aa008c07f822106b60b140de824305ee09a46118b05045639142f18950848707cc16281bd045a06eca2e854d00460f141ad83bb02e217bc4f885e103ee39120dec1f3045a06ec999945d04ee069401180ff0e1a0a640de87950f3a206442186670c2a190c31f8551048605c412985e1137d094e05d862d12fd090e0f9802306b626f45cc91e115f508b60f9805500460d6c148822d18361644a2e422d80aa08841168591180d08b61218291122e08b448c85c10512008c1ad8c2303e6091c02a80ff0e1a08849998b051426391434585e304a623fc11589048513008c1ad822d1232170461181f3048e015407f836106be0b9c16b89011206198c7918b050512246a116c1f30a9a015401180ff078a0d841ad835f077608b42c8945d02e217bc48d85e11852391436182d383ee3762121c29103e6015401180ff078a0ecc1ad85d50486164460d8c1d17a9090e1e283b303e61754a2e854d004603fc1e2835b077605c45ea85ef0486246a14dc02301fe1b4c1ad8be117c62f52148c1f304ee0a3e2b5802301fe0f141d9836106b60d7c1dd90790baa196c3698195051e2d3c5648bd50e6a3c8c3128be0851f008c07f86d3044228fc16a8bd5049608cc31242778ad607cc02a822106b6091c03183a284cf049c0fd807c837f15dc495895680ab01544ce826700aa267492e802301fe1c341e283bb0e861cdc39e8989135e26b419082771d7e242414789a70bde17842ba923710b206fc47d428f8b022ef213bc02301fe1cf44d68737135e1a343a1898906420f141d9835b0776173c4d185bd04ee38fc1478697128a17d42f38e44851f26bc01183c506b60eec4d385ef0513178472242778ad615b45de89a684cf12544d542618d821eea0b7c14f1db903ee01180ff06be0eec1ae8439087a037c37c8fc281ef0c2c45c405580aa198432b80f680ab015413081a3004603fc1e2835b06be0d743dd82670df210e44cf816f21fa03ec70d842b1c7105be02a836106be099c7918971004603fc13081a30f761b044d6870d07860ecc0b787390e6e2624888895d0c960a22133c26103461eec1338bbd0ad609dc2c0816e84ef015401180ff0d8226b4345826108fa1c344d180fb0c8e1ad442687bf0a55099e02a89af04c2008c07f83c506b60eec4d385ef0bc2099c87e80fb1c89099e2f0802301fe015413081a30f761b044d6835b02de163c48485751c8206fc29d8e44837f008c110835b0b8224a411881fd032e26246ec82dd12b905be130805503461eec0b781be84c3008c1e2835b077619cc3388b4f134e26bc121c5e1185106fe4d5847d004603fc386868b0d8226b431f86b5109a20f41d489090a52199c8d4829b12ba02ec454416f80aa068c0b7849317920a3c4d0416f93560d6c1b085b71e1e15ac3308055004603fc38689ad02de17042c5892911a6065c4ae82e902b5068e011835b172505be01180ff07860ecc1b0835f135a1d148888f2305a503de02a802306b603dc0b78293183a03ea0b7c0f700aa165433980fb804603fc1ad89a30b7a26b432e86c117261eea07bc055004603fc1e290fd06b60d7c1ae8e1b1356268c2bc8e3f05c60c0421c8f211c71015601180ff0e1a0d6c1af82fb052a10945cc8657135a26ac4d1895d0af2056c16e82e7131209dc494402380460884220806302dd008e2b780fb01ee0c3c02a8749063612cc25f867d07660f140df85cf13660d7c1ae8bfd0f761be421c893306c203dc07d830f096612fc33e835f00aa1d24791831b07660f140df85cf13660f0c1ad8023077610948888bf9034604da02ac291063612cc07b80fb061e12fc33e83b3078a06fc2e7835b06be0eec1ae84d30e6e0154204842509fa05bc2c385ef102a090c1fc87ed0fd61f34768925106cd090e1ae82f480ab15bc07b80fb061e12fc39b824309660f140df83bb04c222a445c88bb116622ac2c3868d0c92) (ReplayFast.packedGroup 6 0x161c2f7802908564d1470e4081804603fc00e8027078a1cdc1dd805506b60d741cc85870bde19f41af80c90102109427e8e3b0bfe388a040c081003a01541ad835d0732163403f85eb019203dc22384508193008c07f801d004e0f1439b83bb00aa0d6c1ae83990b0e17bc1d9807f0b1a173c2698e1b1c8a389c1f4857724560fe2040c02301fe007401383c50e6e0eec02a835b06ba0e642c385ef076601fc2c685cf0a2a134c0148e1b1c72391471383e909fa03341fc8e311a7a1fb43f58129204a1f5c9d180788053008c07f801d004e0f1439b83bb00aa0d6c1ae82210732161c2f7858d00fe0d7c0f38029181a10e47e18225037e38747148e33275a3432014c01d00aa0d6c1ae83990b1a01fc07d402782b601fc00e8055004603fc1e283b306b603242c6867d0b9e05c40c08029032238e407d807f004e112c22180f701762d24040419187660f1400e8055019201fc2c685cf00460d6c1ae81910856386c27080268323008c07f801d019219f433780550b1a05c40c887bb0d16161c2b5807f0e1a27244e089c3138a13542de85090d6a149c3df884c8323056c9d7418182e20074337802301fe12c40d187ba82e30074337802301fe0d7c1ae843904f625820adc01d00aa08841ad835d00c6164c1cf4029803a0154014845481f727242de89c28103273c22189b680ff007402a802301fe1cfc329807f0bb24ebc00e8055004603fc39e873112c219bc110835b06ba0984263893280ff007432982f30cde015401180ff05fa1afc14d85cb05521892013c9d50b7a273a00ec055078a0ecc1ad835d004e020400e85cf0b060e6200ec08100fe008c07f874d003a01542f588b513d201fc040802301fe1d1c25e844d1389020603f8027003a0a6c040899501f609241258967058e25f207dc01d010203ec4e88027004603fc36583c306b60eec5ea8eab0cea3ec44f689c5095e306207dc01d010227a4013802301fe0d6c3168b9313722f5433a844513890206013802301fe0d6c3398b9317a901fe013802301fe01fc3a086d101f619cc04040fb804603fc03f8735004e1b443a08221045606fc0e0827717a902060e08bd480ff113c013c01d00aa009c03f856b0102164424d893513b616fc121408180fe009c00e8055044200a4040858328ba24d407d85c113d605c40cc8253030208ac013808128ba007403f80550b0624d407d85c113d600a40cc89e902b617ac31688b508a626e20c0c3c5077617bc011835b037e0b4a07dc055004603fc1ad835d1846386c5828e450fba129a040c0270052066a03fc027004603fc1b0835b06ba0a4412386a100fe020460e933303ce15845de86f70551020600e8027045a24d2013c05506b60d741cd802703e6008c110835b06ba03ec04081811a660f7c0c887db21dd0646013822101f602041ae802306b607cc0c08d33003a129a0c0c1191a6103ee02a822100c203ec7a6402781f60154110802705c6018405f835b06ba008c00e81f3030234d470a8119032201f20c0c0cd05c503ee07d835b00460d7402a839b1c2a00740f980cd1a6a06040c8cb830ecd060603e81272719056e124802301fe0b543a640fb81f6065c02a822106b60d7431c839b0ce60264011835b06ba0604699815b07ca134c011835b06ba0fe43f6902504be099c6e6418183e600741ef818106fe1f6c3f783f909a6056a0c0c00107be008c1ad835d02b6134c7c190d482b709241e183b3049e098412a40fb83e6007402a802304420d6c1ae8e1b1c4e0f7c1cd8061019a34f407d837b06fe109c0008c87129903ee1ad802306ba386c1ef8c2304921f6c3f783f909a613a4131894d1c6203ec3dd40cd8132088203fc02306b60a4c71f401d80460d6c2a6801d00fe056c0d38e3f032206f4066893b127218fc0ad81a7003a153402a863900460d6c71f805501fe1c342c888fd034a2a34265415b819a2b4c03f40cd80fe09242a6802301fe0d6c066818117aa307429d815b185d033603f82490cbe3aac00e81bd0a9a008c1e2835b0776069c2f78e3f1c8a03340c8c19702b706442cb40cd8bc224fa03fc01d037a008c07f822106c20d6c1af815b019a06e46108c2300fe1b0c040812f026e365c78d843e837303340dc854d004603fc11083c506b60eec36886cb03822f547558b4f1852503c11581be83830d6c14441b980aa009c316828c819b08840ad81b9010201fc02a83c507660d841ad80270b9e416c06680610186198448840cd86b60d741cf805480ff056c08c801d037a153402a802304420d6c0138c211846069c69e8e3f0382165c03f8ccf00c2030c330858b052a1eec07d894c80ff153400e835b0046069c71f81bd02b604640e08597183e308c610866b00aa03fc03f8b05019a39120e0c35b06ba008c70d8055044206ec0318ccf006e00b47a5807e837306f401180ff0e1a24e448f81a7235220ec3d39222834f06f444b90790326298a0c0c897051e064c83c415b8c1e0152064c35b06ba0e6402a401d84d20154110835b06ba00742c88bca803b09a40e081bd00aa088400e822b044a24e4a2e8171063a18b42f585fc803b09a40e0865b20f2153401180ff0e1a08841e2835b077617cc00e8197046207f40ff81b90192240448288ff2352056c2f181a710720b1c16d8d3f103241640c0855083730f142a683bb0be6)) (q (ReplayFast.packedGroup 6 0x79c2098e9e83cf467c0f3444f8952012c01b8553240e120c0f3844e8aa7154c9038e2e8aa7012c0f392071c6110a62148d708aa3481c69c453d805e362a297d2071c6d14b69038d9088532ee427883df06b24b7c3f687eb0fde3f1c3eb8761249a300c076842900a651fc69791b90d6604aca1b81f708ca20842088aac8a570f641e98e308a53182c6b94527850a0a040ab8fb28a2b4f5c68745099986347226ac60b1b35132e3c187a10209131e08e82e887670b7c68683b31a2d131676887d7037f49a476c84a7037e141a1afc35f09a112fe7e484be893f169c0fb849e897b12f41da92f4897f1fc48f544bd825e028c8d68a0e896f103ca1b44839ece2d1c0a28482896700f427887631f323d9c0a28ea724363722258c13708360ae482744af82b63e42174cc17028e0ba2229c03d1f323a4c94987eb1da2305c22991ce893f1acc1e992ab2042102428b8fa3286d126e1ef849586b211848f382448927486422f91b889074bec6cb446f8d663efa22ac12f0603028c6fd830088a7411c6dd40eba2de46148424051806e00bc8898c0300a203ac1b441679ed6059c4f0443f887e322a228c119080b1024202444fa3f22eac6ca444b9ece2eac65544478826358a20ec5ab083a3e643f58d5d124e09ec27d8d6488870fdc186840c888304ac6f8443f825637c43538aba88574a4c3f5841d807a3e6498883f71ab9104e27b92ed124d0fa601e87631f320fa474a440d87ee2d3c77482f6880b1a9c6f843fb8256047c64f43e9828a051c90d8dbc879b0f14112832ba0020caa1e2c397257e0dd42cc83b10836108c2a993c4834f07440d343c383fa517a1ddc1f500f90ece3f583f71da21f5c8e79283028a109c3d88231878e08c47cb41a7879e080476d8547082e10742eb86c5034d0ea60528f9e873f07f49ff437b840a1b1c91a436187620edc97f8d0c86bf1bec283926886bb0e5c0ef854106ea02ec0ce418b8ce619bc2cd401d803a062a053c01d014d0d6e00e85c6868f00742374337803a42e2194c01d12910c8e00e8a1080b7007402d4321803a46ea068c01d01a10c7e00e9308863b00748b0431b803a2972187c01d20dd02c600e80b0861b007434a430b803a48ba180c01d17a50bfe00e916685fb007477342fb803a3b0217bc01d079902b600e80ac8057007401542f3872e15040ec82f318da0dd405d917685eb1bec28042f3872e3b5a0d7c20b035e175a174c80b0ee90b8e36e82d285b711dc9a142d582322fea169c3df05a607cc5a88f8515ca1024269935685a73e9c3f6892709a62fda15dc1f521ea469a154c2010a7632fc88b9225235906c60e882010a762df49b681b121350a6e0e882010a76481411c81c71dbd0a662078364852b16ac3d8429384222dfa148c1ff17dd0a3e20791a284873e7412183a0851b50349c98a7485133abc2f8427b8b561c7a13bc6ad09de3fcc92942698f661dd2132d0b5210d0986817924e84ab1a8c160425388c2135c245401380264e52127c4052595092e36a8c4e84873c1483591e11f3a160c11294270485058e1018162848f19cca134243840642ec1eb813d1e0a41ac7ce841f044a14f429785830be2090c23684a50d261ccc3704243893e027c8288b3508d908c680c84d0845b00dc76887d724f21564601416989a605a2111c6fb21d9088639893de83cf0f64103927d03a64b1c53e41c188d62d920dfc2110df637820dec12d207906e64e681a325a906de10083d10a8e0dcc0e99138836303c402b41ad813627fa0d3c19b03420614332863a834b00747c941a3835a161478e41698da20f545fb81f327fa2b941e38ac482c316b4892863482bf057c0b4816502c2299a0cbc661200d064609e91e100e211c40ad418188120dd20b8c70d0a0905ae08e871a82b70074051914d022237ec0ae80d301ba0aec05f40ff9c96135472640fb807a0fac8bd800322b503de1c98705202503361ea8c7d2865032630180ca810300740d881b7005501fe2c08f1c80ab49bc78e8f608053046c013d0f5182d008e2ba84a6803b01fc013863d00aa007401485b705fa008c07f83c307660d6c1af80c9084a033404080bb017a444407b88e90e8605ac4cc40cd804e18f402a801d005216dc17e80c903ce03343378023078a0f0c1ad83bb0c8e192c35889e712ca092415087bb14ee1a942f789db05f217846ec40cd804e18f402a801d005216dc17e802301fe0f0c1d9835b06be1cdc39880c9084a444404086470c962592064c0270192278c32689bc8193009c32480c88103009c4f1864f12d500a601180ff003a020439b802900fe009c31e8055078a0ecc1b0835b019a38e42e785d50b1a2442066c0270c7a0602040c02900fe009c31e801d0cde015401180ff07660d6c1af835d01022e4c1cc87bb0b1a14b471c84fd084a38c420889bd0193191c4db4081805201fc013863d003a015401180ff078a0ecc1ad874905fe0a9471c83470d0d00a6013863d003a19bc1ad802317261eec254805501fe0ecc1ae802908560e6470d858d0a5900a6013801d00aa0d6c1af835d00fe10e41cc89c90b1a191c4e14027803a015401180ff078a0ecc1ad835f07760d7403f80270e6e0e642c685870b9e17bc04084a9087200a470d8e45085627142f089ca8053020401180ff003a009c1e28737077601541ad835d0732) (q (ReplayFast.packedGroup 6 0x1d41bc803e806f01d41bc803f0c1210a403a8379007e0bc41ef8cf31bba180c3068b0d1d3e3a8474986fb07be3774493802f006e059c116875d211d10a603a8379007e0bc41ef91eb0fda1f341f4807506f200fc1ef91eb1bba156401e8f9919f5031e06391e487d3148414c422387ee088a178c20f07b20de40388075007a00fc5d58f990c060bc410383e919ea36f4017881f182d0fa691a90dd0a2e196c1b08cef1b6e051c7b5436184f6014437142f1807a180c7cc83d906c601c41ef91eb1ece37742238c9f19520fec2d583f704f60bdc658827788be09da128c07506f215ac01f41e789d2103c2dd405187ee114a020c47505ed00fe0f3803f04a2010402882f120a635bc2d3803d16b6126c68c8d6708ee0fdc68684c50fd50bc62a08361257d0146020825109e2079c01f82f125be1fac3eb82eb07ee1d8c7b39283028a014468c43b384163eea178cd0d0fd63b448e781451db208441ef87d717da3f5401984a70a9a17c41d982f10a7e0e1633880a3280a3abc791934107fe518a178c67103b216642cb94391d5e125c11b823d00b2018403980a3280a007432b928e85d30cf48f642958a2e0a62020c25103ce00fc1ef803d052a325c96f82bf23f23e643f581451a32359c3eb83f708ee49342138040852b079c01f809b04a20a5417482f11a1a150427887ed0fd63f1c76882451db2325410881d3047207f43058c8b193a50dc5bf83b721410bc60f3803f04a20a542a0809b25be1fac76887d71db2300c108854d03a608b42cb823d2872125a174c3df05d232642d587e91db6082c204843e85d300f41ef92df057e47e47cc87eb028a1f5c926842705d2346c6b483f708ee409a174c5ab0fd24c44116820b077a0fdc7578ead1a2d0a5601e84f107be0a545ad82e919124b7c3b18f990fd6051464a93790fae0fdc23b837d28c63bda174c03d07be4b7c15f8f990fd605143eb924d084e481c6878d3908ee0fdc020c4d100824de214ac03d052a32647b38f990b56322464a836105f90a5601e85db25be0fa47cc87eb1a7a0a542a8425183ce00fc1288c9313fa0ba46b08ed1048a35741fb8ed1048a357460b8d1508ee357c93488490c163592174c5ab085509460f3803f1bd200f47cc8d5d07ee0f7c3f58ed10fae305c8e7924d1a2a0514028c42726f211dc2688041a8c63aba01fc3df05d213c40ff805117ca0264214811910660ec41db91eb03a21fac3f98ed10f263b641088235068205ec0729077003600fc020900103323c7434885f880a30ba41c285db07be094402891eb007a2d6c27883df06b21fb43f591b91da2117c8e7814505e20e8424f42f187a648645f58d8480a300f45ad83df06b247ac5a387ed0fd61fbc0a287cd23721f5c3b0845f00a248646ca405189e2014490c8caa84a3485c0ff84f1089204ac0fb8d0d0d66074c3f687eb0f72208476885171db218dc108825105e208da224cd0d08920f7c1ac87ed0fd646e4768845f1c0a473a224d2df03a607fc01e8b5b09e2176c3f687eb0f9a3b4476c821108924ffc22584d488931fbc3b087eb0fae1fb43e68c9f00a235ea214c09910660edc1d88be5023207440ff84f1089e08fc5a7834100ca41dc07284bf02f5019600d803f00ca0662174c38505d200f47cc8dff0132485c7488cf10c163a7437d822d13f90ba601e82e91c5e3e64748920719e2026441983b70c161c7c74e42e985d202642148832888707dc26342e9807a3e642248cc919de2be42258cb903ee182c67b871f076e110c8e38ca702320ba2225c13b051911262218fff0a59110e09791c708530ec41db92f0870b10a425b84431ece0f7c1c28dc507a600f40388f991d460fdc1904443896e10a4278844308921d8c7b3814524363712221c4b70852467c2d583d9007a01c4019844b1f32481c88392811c6e151429a8442896f485c9638429096e0f7c8f587eb1da23b64108844e896f00f47cc84b70ab233ea25bd207090510a62148e9907b200f47cc8e91063a09ec6dc8e9d028e13ec3b1445388ea16cc17b4429a58e114a1c2c5ab227e151c76d845107090fa696f87ef0ec21fac3eb87ed0f9a13c402841e783ce0fa425b84b30bfe35c4214854119360e5c1ba840907be51fc69786b3088112de25985ff007a2d6c2788d3f1a3a4b7c3b18f990fda05146b58fc708ee518c25b8d2e896717fc6b143e987d200f40d58b5b0bfe13c401e856f1b8e1d8c7cc81451f6e3a921f4d2170bfe0fa496f87eb1da23b64108803d16b6111c227c1d903fe026411c4447807a111c6688d99057e3e640a2921b1c75111e278803d0ec63e640a29207195e486c67e43e98bfe13dc1f4428d83a60a320f3c1e7088e35d42618d60888f079c8878447098600f427892df0ec63e647b387eb028a35ac68e87d726f211dc9419463084e3abc10090e909a1079e0f383d30966485c2278f67239a3712297cd071b9200dc5a38f99028a486c75344b383ce485c74c844fa1f2467c1d041e7889e154c0f384490aee37dc29741e783ce12cc1ef835925be1fac76887d7007a3d9c5a38f991db2129c6e081450bd2462490c4553889e154c0f38df71d21154e6fb8e92889f113c2a985610aee15647b382911b8915de8cf844a8adf3d9c0978dc68ac3079c26184b28ab313c43b1814524360aca2a9c44f0aa63a648cf8cf08aa7) (ReplayFast.packedGroup 6 0x15342138f9901f60a9c0fa8136854f00cc01381d1281a152429b82a71b8231d42c642a79da2473c0a28ed90422128c34e835e851300cc013803f01d200f40118e3101f6365c27892531f322d1c3f68e39028a409423b946315f601f2013c02722020a240e8802720a6349401f825f0a110a26013910103a2009c692911f262e414c1bc82010f0e3b6c33284090a8e0f4401f83df083602f43aa8e9b18fe295c2244027807e009c08c8289054e049c08d844f1852166c6ec444f807e0b8c1698add1b110a9e01382890232074401f82a70f0a0aa49b242a7804e0a2401f82a7025238ca153c119007e142401f80cb06f21642144c201007e008c2d582891906384c15381271552183421f42898232074401f812705121e141548d80851300f41bc85ab007e0a240658f99089e1646100903b03a2503412f854525a60e643438054804f080401f80270b22320c1ea803d155e30a47208f991c76183472486d128b230dc2ea854522fd166e1008595827e25ca2c9c1f50b151646013803f155e38cc01e83df25be1fb40469025028a3e6407d807d1c76366423b946305e307d46ec40278402074401f85ab05e2320c5d98e13155e0a9c2c88d95004e37522c8caaf007a0de47cc82a70b220c6c95e8399135215fc48345919b260054013c1f5004d0bc62d58201007e2abc144853b21d24bc2144c03d1f320a247168e2f04f6183471a4289807e03ec01e85ab1a1a3e645a387eb028a3b443eb82f126223b6425380a3077a0844144458f824e04da2c6c2b9243e4d022c5cdd300f9148e09683ba835f3b6c211841b225e0f442a381ae8a1304a40938dfc897f308c08d85771b2d104e0fa92d6854f16ac1ea82fd0039037693682a6807f104c06e803f004613dc3b18145028e1422256d1011ae9110e2ff8d3e83930f5463e410f884245fa06ec03f00460de4256810f01ba072416f8d6681bb00fc0878379039212b401180dd007e122429440dd807e043c25680dd00460de46b781c99ff251f2087c10f095a037401f8033004600f42918f991ace2eb47ea860b1ada160c00a844328a6345a087c3f7007e11ac25680dd0066008c24484bf0c1635046b98bbf15b61604903810f193a110c68f8cc3014604cc0aa815320be2c640e44585843a086c0ab8f092802453a2c1c1fd027e2b3c12f86c92875160609f828c8393417c82481c9050d15de567934105724e7a256c03d01ba008c25686090a473e646b444ad81ba00fc0118489095912fe01f80231aee13ec3b184b5828a051c9d0441da5aa04fc12f93c2868f07dc9274299883e0d1c58340dd807e008c1ea80dd221e441a06ec03d0b5600fc23e80230c1a08045d98f99097e0f04978401d8b560f5403984710266330c05182f71bf6057406e80d3268e4df400e830f235a4cb201fc02306f200fc14c841d0c06148a20ec29906f200fc01184b5053200f41bc803f00460f7c7b391eb168e3e643018d1d0fda1fac0a28d6b08ee1f343eb82012506109c9bc94631d5e13441df90c521d20a5469f429986f200fc01182990ac20de401f803d00460a647cc83df23d61fac76887d71db2129c108841d0c1235a220ec54d00463b142564299853200f4011841c853316ac01e802307be47ac7cc87ed0fd61f34100931107ee43a428b829920a634e22b7d40d26820ae48c045618c123582291c6091ae912de2d8921f06e112d63018d62895b182425b44ab8c1234f220ac523082a0d92241c4532372120c92987eb1da21f5c8e784b52505120e25684ab0905156637f8e00890f135c243412588ce04922a9cd750aa318246b8452f86f251f2296c4171db501062d7804089ab16b49e444c78822102c40344c581023cc225fcd6d0636359225bc60d1aed128e1fb84d1078e17e2244c7c90382051421384839eb6473a144c54d28c60a2408b435f8fae4a0c2138ed1239e05141fb835e88a70f7c3ba87d90fda498a227d055002911260948df0888f4ac49368517054d10fe2d58bb31f9e052a0f3c3d51966079c668442b87ee436a214ce0d24150dce078806c84ef0cdc0ae42518b562dfa118c5170301079e36e923483230eb40f341678b562be486f4037998604f42388dfb229e0f5c038819117d60c8440b80368047529c011410589961dd2043c1470562047408240378982128a011c1670c1208c40b38087006e14ac5f591c7106604dc08c812f013236ec6798147182e1dd43bb87830ec21f6c15881010006008c772423182ce021c01b825106f20f64107913f233e04bca468dd11b22305c3ba87770f061f6c974860d1c6638d413d934d1c59021e0b3860906e602649d4803d02ce180c214803700e20f7c09b808707a642549e7811923d63e645a38f670fd637040a28dc91da21f5c1fb8ed925060844213823107ee2dfc17b82771b9503ae1e980711fd603ac20485b10912117c17b40879c8a021c09783a99ece365a043c09907be021c1d883b72622376a1b9c03d02ce180c214803704a20f7c1bc81ff006647ac7cc8f670fd61f5c941842708560f4c1b98f91025e18241e980710a5e37045ed805120fe11cc1d4442b807a3e643048482885300f401b825107be0de41ec81670c06467c89f812f23d63e647b387eb05e2523422342f18b56414c98883f71b2500de01b836304a20de4116c09903fe2f941cc806e82cf)))) (q (q (ReplayFast.packedGroup 6 0x3b4498890bf07ee354a1efc023233e34d401e83eb06f207442c8940d0262145c6898c1722f61dd400191c48667032c71241b98a2606e2027c04f0eca1f545fd432b8416097c95242e380e6050c28541a580e606920d5c7332465059e039847905ed03e654785791525037613e8f1d067500fe30481aa804700fca4f802280ef288c681402380ee008c1bc947d06b20f7c01f802301ba03e43f69025088d03e606e80f9004617fc0b340dd807e0b8c7c3803300ee008c1ef835906f2469c3bb87db01b90b8e17180f90046059a171c03f006601dc01183df06b20de43f687eb0fae0376253854d05c6037467942e3a1f2151c76d83d104020e8420d842303a619b20b3cd0d19e903e603b82e302ce008c01f83df06b20cac21581f901f2111c03e877508a604641e491cf014605145808332888f07e407c807d02324fdc1e4442b87be0cac1fc84d300461d9c812842b08a60cce6868cee8657059c01f802307be0d643f687eb1da2473c0a2902503f203e48dc807d08be046483883c882cf01dc829803d00460f7c0b38cf306560fe47cc84fb19f61224684432b80ee414c011816719e61fac76891cf028a330c60b8cac82cf01dc8298023007e0f7c1ac926701bb03740b3807319590b8e011852e820f01cc08342d3961a33ea14dc7870a9e0e84527428986ee09e42a3904d0a5a08040e994832181059e8128b8501ba32b40838523026d041e051827903fa097c2c693eb0a6e490206ec783204a048c0834077807e527c011803f01ba059c667832b01ba008c0b38ccf0c16334c03b83df06b212242418cca83cf07f40e9809b0471059e06e8077004600fc1ea81671966079c6688603199a49f42d0821703ea0a6a0f3c20107aa16ac5d9927d19a61834666416784020b1491e948503cd037601f80e9007e2abc08c807700460b8c16983d50da2032c30180dd1982048456e83c881bb00fc06582010062008c88381670a2e183406e8cfe83cb180c3068d0a80ef01dc83a803e80ef008c01f8077199200c407480cb0402180c67a85ab213e183493d8cf703ea1c7c65c844719dd01de011828903ca333c0118289007e01dc195ca2319a101de0118289007e04a41ef81f90b4e01f424d8767204a01dc66541e580460a2401f812903ca33443018f87199a4094a44807c83cb008c14483df0b5607941fc925509de332c13d8cd283cb008c144803f02521fb43f590251da24c4403e8ed907ee07948708cca81831f5c253854d1da2473c0a28ed9042216ac98885f1077a43a47fa86710d2602ac08840278bfe38ca011c03f00460f7c1ac802703a203041958ff928fe0aec0f993c700fa0464199894a865700fc013808f0b1e0cac094812702363744a298d7a8b1f030442d803f004e023c0e8802303fa503412f92d50a6214fc969802506560464094811b14ea509481d80f10b1e2b3c2cd8bc71bd22e3c3f6459b8d9218ec14382b7062d163e08c8963182a24f415a861c898738341334449828a1dd48e7429b807e0f7c4258ed9000a42b2060c03f0046112419584c3053604640948127155237e403980a320d6107c7ce80c1018a0174187456f879e107ca1944c38656112442d81d1007e008ca06844f0a6e04a414d88d518ce163225fd21304cd113e20f837e889300fc01381d10b6e008c195811906fa049c381437d83fa50f21afcf0f27850cce6f480a31ffa1fb2195c0271bd21fb48129043007d0a6e304802682bf0c3c0624027807e00cc0af81d10536009c2b7841c804f0a6c0e8803f004e496415dc5410655009e013860302be00fc1ef82bb1bd202340a281471986371215dc15f004e130c74c429b807e057c07481d100660a6c251837c85370a6c0af803f01d20d7a14dc15f007e03a471884c3004d057e019815f0536320c8808027007e0aec09386030196375215dc03302be0a6c6419101004e00fc30180cb05750a6e641910103a200fc1bc82e30b360e648678c1c82bf08040e880270bb600cc01f802306f211242b5911f0a762df465f87850536032c9939117038e033c9128263030a15a42cc859700c2502c9978237043e0ce4199940526d613dc0d4815f1509112610081d1004e176c025803f06f21e1c2278d250a8e3b6c1e8825f04c6096c204841b017a1a1c22481270252180c6fc4449806600fc1ef8603089207d45508aa315162a943208946889337e45fa8449225e43ca227c027089e12fa15dc027007e180c15d8dd4897f180c2618e2e889f032401f42899efe00fa013c033007e009c0748289089e12fc2b7c1d1083e0dfc2c744bf83a200cc251c127026e07f425f818525a9113e07481d100660df420ec12922822fcc635856e86fb04a471842898066009c01f83df05120df474f8de9011a05140a38cc31b910df60198027051200fc07d8dc909e200f41ef8f9907f22d1c75387ed028a11dc8129463226a01f2144c033004e074401f802307be0a241be83cf083e0dfc09b94331bd21fb40469025028e2c5403e437f83fa10721bec033004e00fc074828906bf0f7c0b682a7828a051c6618d9685130a240198027007e0f7c153803d1f323a4c1af813703ea01f43b3902500ef1fb403b842a86bf00cc0138c6b03a200fc1ef940d0a6e16346dd89371bd10a9e1448033004e00fc1ef8df323d600043f687eb204a1f5c03e837f06fa) (ReplayFast.packedGroup 6 0x10341fa85ab169e01cc30784790146277430d861900f6414c10084770c56046418e85c90a8a145c0cc801b0c7a18e477d9363081202e42ec8067280a05140a9863f068208ac7848a870c8205b432384f71a6e13cc3c984ea8c8f0d943e88fc90c8e45ac6b2464789e205da0b6c3e502d9190632091491ba2191668683e5011918fe11b82110c7e190e3168b0b10362c8c1678b268c7f18fc320cd27167e348231fd1490a16374231ec0a3081a026c11f82390c7a4a6c06183a326c63f7231ec47707ea1bec784902d02a6435a315c0a30bfa448477d80c48c37028c100936d0c3511e610e815508f1186e63c804e8c33073c8a582fa835b080404d81ad0476280417382cf141e205c501460f8c1e0fd42d58b4f081a080403d86190a02186c31585fc8c370fd410081d10c4a010c0d28073014627742d58b4f081a186c31c4625843a189230dd05303a201ec20683f50b562d3c10081a10a8a4cfc26e811900e60d6c28b80a30c3518e63c892d11fa5186e27b8b4f08123bec2ec9405028a18b430d83e107f21fcc3c981768c37186c0bb462d86822c84585461b8f1a1e4c3e684eb06ca38b226ec0a309ba031230cc0730146277430783f50b562d3c206820120a6026c11d861b07ea080404d823b20a6186230dc25b22960c3c02783a305d118661d18617944e28cc17382cf14a6205c51d460fa0a6183c30c801509ca103430b81190a02186c315c07301462774021840d04020fd42d5825b016e02f418793171f3620c41c1833b263e013a30dc043034a01cc05189dd03a20f841fa85ab169e080482981a10a2e0fe43f687cd0c3610243c892d101e62c641438625a3da0cc411b461b95fe0d946e84619991632cc4638cb88c2f01cc05189dd002a0fd42d58b4f040201ec2fe80c5017e102478c86171916420465c461787ea010c0e8903b01e20e240308cb68c1f012c04d90530c1d1856a0c830e847708748f6833104750ba61fa85ab169e184c10e82e88c274c7c8a58fdc8c1f005428083a309ca292a2fec0a300e6098c12d933f1bf646b48a5830f0ba117ae20685ea8bf32bac57982d915dd17ae03883d922760fd418d85ab040e48d45a78bb32216157480d427b87b216ac03883f705ee01441038b4f04f50c2e18592548bd300d47cc45e38a0213dc52545d99d5e4c9415e427b84f617622f0c3a31fb917662e98f4326cd175e09789e48b8f36fc7da45bda67e44ea176c6ad05160d140a2945705d916ee017881e8b23053c0938446882f11ac31d84311fba101c20b83a28b1f487c6eb45719aaa19e46ad452f80123b4a296c2110a170f946868df30fd6000451044f3a16e132441f8d4082cf0f440b3879e89df316c98a44cfa63a362a24dca1d24ed121e8d693228907047474189d888a70bbc6af442b9a86032c70a43799e3a17c21b0c1d100ca50c2185c7ed1f8e121a13dc5ab07ee1a1417b42158c3608543da4265866e0a1a0e1d049015200aa027c5d1244a3f8a00ec01d040e4b1c8f0804e803b008c829801d04020de42d581c3009e35541cc83d51766356c33c8361061609ea0e1c023003a08042d5853b24fa4aec5be81d321d20f54700869304be0b7c6238f3b1aa64f7c5bf401d8b5600747e7804f03a6080495d8b7d060608dc29d90e9108e446c9ef8e00803b008c04e820120a616ac00e8265009e0f54185910725020c7428b8f1b1ff645240e1892084cb0074011809d20a616ac93e83d51716388429180fb0ece363c7688482803b008c04e90530b5610ac132801d009d0996011927d07aa114c29187670ed63b443e782648857008c2158ffb0eea40943c192491b1e4d3471144539c4239cc0fa912884cb00f40118453211a0992241d1cf1db20514108847987ee11dc8f68eaf1d59114e85f8e72888f139c9b8440d84f21eaa1efc7b30f190d8695e89a884cb42fc71140c180a21032027c02304ca0f7c6718361005a39d482982011c4215c408c80c11b560484027809c8183008c1328e7507be338c1b090531c4215c408c802d01822d321b0c2650046354403883d9041e081c04e90dd246a2eac32d83611b5610ac73987750f064d321efc02304ca00f48cf8d511cea16ac8298e2107be1d9c7689311217e0fdc73943df80460de493d924903ea04642c8809c84cb414c132427b85be354a132c02304ca0f7c13d8332818308145fd80c10f9509ee011827b198e04a4865857522050f7e13280230666099413d802301f6363c01e85ab07be027429187671da24c4485f83f71c450f7e1bc81310b2109ee2d5802304f60274096924922921d9c28b93110762441a13dc5ab04f63b4498891cf077a0fdc0a29463085509ee3b3925e84cb008c1328e251aaa01c41ec820f233e111a132c03d07d6008c13d8d35041e44fc5d581191b1e051c0e1826484f709ec2d583df00e20f641078447840e44fc5d590dd246a046428b86a70cb60d84011842b0eea3f1c3e691f106d200bc672442b807a008c85f8c171b590f7e01e8023192200bc215875d0f96133a13dc023233e0fac2d5835904020f7c04e812b088e1dd43bb87790fb62034253854d04f6354c23084db029e1ecc25d83b10dd63aca13dc5ab0856217401183f704f638046ad86eb09e60d1435685730e5d111e01e8023239e42fc60b81451aa6344c1fb93791d5e3802215c03d0046)) (q (ReplayFast.packedGroup 6 0x10c7d0854504c643ec015820b03a2097c01292d525a60a1c31c80f10c7e4df40ac426581b20d3401540d9808a0744015804501b2010c7d083d907720fd4131820b047e08dc0c38b1904ca035c06880610b39099610580431f4217241fa826321f6097c9c5937d004a4f7406140d98a02011401585c90416095c189826f04e209cc0218fa107ea098c06c80450056095c0ea8ef3031f03cc15640d98e920ce434f937d0585031606287230e52297a062ca470e3a2922055c4732139013e12b818f04c90116022802b00f60fd42d59053081a2d3c027837b220e4b2c2a284310182005c18e404f808a1034055804f005603144238506818b0ee4022840d0156013c01580c5069e141a062c18707ea16ac5a7840d0416009416340ab87ea16ac5a7807107b244ec02890a5220d013e015804507ea16ac5a7840d20a601ec027837b220e4b2c2a284310182005c2f0404f80560114206818707ea16ac5a79053041601ec02785d126621b64363914b0c7610c42f0404f80560114206818707720fd42d58b4f041601ec2a280c5069a026c02780d90dfe18ec05584310c323d742f6823881b32d3c79a8c790215013e01590530746013a062c40d030e0ed41dc83f50b562d3c1058111058e062462b80d906461322022c30d0056082c0228ed500f60fd42d5905306f6441c940840d169e253c2a28309060618ec2fa822b01890c36015820f07ea16ac5a7840d008a441c015837b259602941fa85ab169e1034829820b030e04441638c57002e10d42f042c787ea16ac5a7840d0416061c30c8110841b20bc7b781a080c7109c6f240458056097c1e8820b00f60fd42d58b4f008a1b6436385c907664dbc920863b0bc20ff453f832a808b0f441d1802b041617441da83d1008a013e392854507ea16ac5a783d107b20ee41058187081a009430c92d500360e24088834d067a0a1c06b863f117d01161fa813128c637ec1d19349070e316c19e402b809e01147838a1507b201c4106912d246a0fd4021826322760c3401592cb031e018c20180611fb9054601a85bb02a101161638545009e0f64038807b07ea16ac940840d169e0c3431d8f43014a011412d830f0c1e452a022c0710a8a0f641fa9281061a103403d85ab169e18ec89d84030a8e0c741fa85ab169e0834783801b008a066462b82290dfa47b2163d12d009d093e5898b09058e2c3a015c3f50086098ca4d802b049e44ea1adc4f70139018e02185450a8e029406183ff26c60d6c1c4802100c60662168c2d101390bd63a682f50e8d0e0e1fa804304c601cca4d838281c710d407140b381664e42062c0a5018a0e8c1ff887d06b50e0e03985bc867b1c9430943398e921d3437e8fe685d300c486942dd9d5e4c9478a42d985b22d4c3948b3085b31c8c390871d165d0a8e38887211665098e33a935a835b06b41679288835b28bc16c8a38832f28c450382cd05ba28ba0b6c74d0dee43fa050c0430141036e1fa80c70e020e0a063c33d067217d2050c0a101b603c49a380e2809f0fd42d58b4f081a080403d8187018e050c03980a313ba05b405e80b704c6096c99f914b061e1744027861b263e446431d86bf105e140c418416d818e050c03980a313ba04640c3816d013a0fd42d58b4f081a0804829807b035a145c2a28619267e06641ad81970c723bec20485d9280a18b40a2823b1a6a388429184ed0eda3f249ba423ba2920d946a887d109da3f2a0cbc0c7040210341fa85ab169e050c051818700e606b430c8199003601ec2a2933f06b62774829809b0c7a08fc11c81970f220a8c94d8a4114f614041c28744832f080420683f50b562d3c06381430146061c03981ad0c32414c0cc801b00f6065c8298efa835b031c0a18073014627740c3840d0402414c9b681a1089a013a0c3c3f50475044604d823e81a74cfc08840c787ea08ec0b6809d07ea16ac5a7840d0402414c03d8025018e034c2fe825b1ff63c548a5830f261e232c46282c9119a0d2439a8f7701f33cd423c40d3840210341fa85ab169e009405f80d320764b4c8ae40d3840210341fa85ab169e009406280c70a8a05b404e90531df610942ec84011ff606b2063c201081a0fd42d58b4f004a05b404e9053220e4cf49b683b91ff6452c27989dd005605640ab80d305d2031c2c4934714ee061c07c8333866635520cbc197063918fe9b180e28c5700840cc460f843a47b437e8f3881f3183c07c461595a21c4c56a460f8afe15ec56c449b956e2a7c1648abc87070fd42f7838309a1113617481d1074505b60b683f504763c540a1894b0b562d3c206820120a6126c0128615089a183c02181d120761944279847916320084830444d840210341fa85ab169e08ec0128f731606452c14184370b12034c9a382e9117e0c3c53b88e311b2113444e461582b21852012c019004a028462b819904b60a1c58c90608c2b1034307903b09e613dc28088dc8c1f103404d886309e6186412d9033047d126e1fa823b02da050c2d58b4f081a0804829910726da17441dc860f13ba13cc143814502b2034c45f8efb218e0944108849a89d713ac3be927687770eec3f9925287771dc41dd460f814247fa279c9dd08f108ee100823b0c4a074404d4479850e452c06d83891a5a0e8a18ec3a3071105b6307847900e60fd42d58b4f081a028c4ee861b0c2a) (q (ReplayFast.packedGroup 6 0x12400e8a2d0056011406e895508f63d44310862f03721b8a06ec1a1105e49ba062c3d5220d01ae1ec92148093007400f8a2d005616ac29a85470a8a172402480c1030e01ac4aa81a303a20e744d48893008901ae00e801f145a00ac2e585350a8a01240c38547046e086c1cc81648093007400f8a2d0056172c2a3804903a208dc10d839900d502a66048c3118722e740188d8a80d707448cf854702c901262a38517003e007406a801d003e28b40158547073a02a44aa81a302a21b140e285ab00d609fc14080dd00924b2c1e080c482a3140c26f8b2d16822d0c2b987291cd902a62a3801f073a0074516802b0b96145c2d58111046e087410d92331e3a43b41de80a9102e035402a882f1e9e4e4402b8c5b022e005465a8dcd02a235f206ace4f19b6398429e8e188153007400f8a2d0056172455a8c3d0a06137c0ac8af701aa2b9a035c01f034648cc2f8822914a215cc5274057849e17e42ba8b29059e2c92015c01f0b5600ac1fb80570df643b40b64057a50205b41dc802b003e015c3808671031e1bfc965806b0152173429a83d107ee16ac06c85f30a26203c0cc832907323e6a0c7d281003e00ac1fb80a9031e0f641d090f91e060074055418f8b56080411381c522461742054c02b07ee007c2d580a90df61d243a390ed1e6a17bc27e931724e6173c2b283b90c42058453d8a79251d02d605a928c815305b400f8547073202a20c3c5ab00e20f6406041659de6015402240c5814a0bea054c02b07ee16ac5a78165003e14d42a2819303123cbc0ca81a321da037491a85f30dfe0ee462b8229066e03141c280a8818b3abc32180c5029505960b2816d840217420b2c2011de648d41ec90f9003e007402282370436015207fc1830c7101ee13e8331065a0de2015c201005501ae0ea81890386072a015c02b0b563fd45a785d1003e48d402b86f7259603741dc807b00d60d4406c90490be6038e05284c480d7007c01585d1246a015c0358eaf0b563fd45a7807b0dee4b2c06e83d90772145c8628bb3003a009432180a504b6038a07cc2a1014a038e824830e80d700ac2d5807b03a2174400f923500ae0f648628bb3003a4ffc2f6806b0e6e0bac1cc8af709ee03fa054c2c3271501ee01585ab1fea2d3c2e8801f246a015c37b92cb01ba0f641dc9367218a2ecc00e839d00f63abc05481110e7202ae1ce80450136287a054c18918ae065419b80a901a24dac05f407b8b563fd45a7923507b20ee42e8834f0222062462b833701a2026c52189f702ca286202bc5ab076243b2010cb9d181230c461a8021187100ae00f801d0b56414c10092811fea17441ec83d5169e145c29a854521da261405581d10a06137c015807b01b217cc2898565101e0664141839900ae3e6a06cc20120a6007c115836080f70b6472a8e5f1a9e387c0108e66805720bc341802b00f502ae1008ff5003e16ac2e890ed01ba1c1c318928107aa414c1ce84ff1de63bec26f843916722d0c2228b3c8143185c012407b86260092022cd4901963862015c82f0d06190a012c09d1a46377c00a8dcd004300c43a9401f803e0084012824916f900961fa85571d661a4c2d5833b169e14ec03d80250b121bec0e685972236194c8bb8ad70c7500961fa85ab0aae0cec7598b4f0a76447403d923303562a0c39a93df02da075c0e684351eb9008665f801f808a216c01280210636011401583f50d8a1b5c00f846b0086098c03d863b0832424a015c02507aa4a02010c3f5008a010c1318025224e0f5403d85ab040207449609107250200ac11b81590a8a1b14885863b003e008458c80f101c500860109008808b0fd401280450636005c131801f07aa01ec8839281081a15143628416808b0094022802b87aa0fd42d58201156a441c5a78355176615141a981cf00550116012912707aa01ec1fa85ab04022ad42f59107250210345a782dd1766061c2a286c52216026c383868110f208fc437843f032a06b2015c07b04da0a74236862b2939009602281d100560ecc1fa80450086098c01580250142074405540a1808a074405083f50b560d5406c40db829e051c6c940d98056082c0128ed5008a51742a280a100f60e0c1fa804304c643ec2d5834d06f64a040ac894f061203e2050c04503a200ac10580251daa01141fa8ef30c4a01ec2a2838301b2082ca2e83f50086098c2d580a10d8e48c49658f35050e10d41c480a9008608fc0ac806101c5036612b818e8157082c2d5945d0156415c01092d4814301ec2a2838304be082c0cc831300420b0c351913a804b151401585c9004a141c06c868700d70d3c17a40258b560fd40158045004a036406d83550682151434380431f420f641da83b90a2e098c87d820b03a20d3c035822b0be647b42af86ff050e4b2c21b80a909920c3c203814502a6102416180a10232078c139823b2292347c7b38d64847735043228e3483c70f6428b826504de0ccc11d8e211b1e19e48188b1b03c62caa137c60d07b2443c1f2808d24a5036e0218fa107b20ed4105826e80d70fd4021826300d6019c06d9313086e4aa2137c3f50086098c0e88237030e2c6421b93e70b110366015804500863e842e483f504c643ec105827104de4be412b834d01b109ce11d8e2a84cb13d411d8e8881b30c4c18c863902624f72012c2650b560fd406c8355008a) (ReplayFast.packedGroup 6 0x4d7424e8b570cc21c74052946516a9035610280d48043044455880e1022200740a8809d004234d409381651906331a0a8cc1101f1044608880e102a202741a2870d0a06139c00e816d07b2081c34d81871cf21bb40c4cb33029e13bc5744187840e1c3400e83d90d360d5c04e834509ce118409584d90ff6061c37683ed16661dfc2ef8b1d0456296a0c3c12b233e00740b28cea82db04440708151013a05b46a8812724923cfc2c8416d82da0d5c09586ad230505b6273801d1cf23564230812b0d5a0ba20b2c14f240245942234151841e0444070801d02a2059430084e707da0d5c2d4816d1aa211840a7901c82db00c41f6814f042e02543ba902524161e1473a4165803a05442738e791ab2118409483ef029e2ffc924415189ce1bb43888e791ab2118401892b88223038400e8e2108c238a437684e707da053c10b881081c72b3417b40e181c60384558801d0c1a18146b884e3029e47d464d81df022234bc1a280231a9a47d464d8ae101ca28246f44111977603e2071c0e1003a181408883570c0a138c0a8816502da467c6b18d2f029e04ac071828a82cb0f84271816482db0f842718cc1193633d41a2812b07b2081c230814f07be05da0a8c16d02a2467c9a58d6282db0f840b2c3f90fd63b449004151841e326a088c3e11a7e38cc0a7919f19a23fdc3bc8fc90516083c6ec410d8a0a1b6a070cc490c0a1834070801d1c82053c0868dd9024e3d5c6418cd0821b007461480f9840a02a2070c6050c1a0382071c7fd09b1038600e80cb1c663904011814f025238747ab8cd103be10a4000919b01bb039457040d98c0a38ea06ac01d18be02a2068c653008a0832062c6150e4e1c5c56f40219c4a1804714401da0a600842d5801d07aa49f2061ca450aed030696081a68157046c7eb40a998661652052c723054502860ec82ba810329ac0d7407f87e6162203dc3d70a5501ae29a84d480d309f428840578b4e402a02ac36f00d101260398320805713a4400401f87261c1200ec02b004214ec1008cbf16fa43a4181860f0692008429d81d3019e080465f90e9003a007c51687350e7e47b42cf822b03620e6a015d053004200ac64180210056076429d8201197e08dc024822100423f5400e801f145a14ec01581d9019e32fc100832500921afc31d86d32002071c8748625046e08449029117258e15ac75980550b3e1d2c03084d30a0210ac02b936d0c362c6480888bf086610246968145077613ac6a240579a46032c6e640558cfe161c1b98b188093007400f802b004214ec0ec8201046e32fc963856b008a141c9ef842b166e397c6a788c71c3d011688d8ee303ae0682015c021258e08040e98110804b0c3c0614021803a007c516802b00921afc36986d10b56414c010807100d6467c13d8517073a035402280810f4a0092022d053003e00848cf839d1e0e0074516802b00921b44369827b0b5601ac0388189034608a410c82470be2315c62381ab00f5009600e801f0042467c8298a2d0056012436886d304f616ac035851701aa0e7489f807104021afc11b8081219e087410d873d0e6201fc965881721da2bdc1de835b00ae02f415080a5080e2c64070830e8043080400e801f145a00ac02485ab00421cd401290e90bde47b42898227033500960248021003a007c516802b0e6a1e9482986bf0b56145c11190ed018a0f0406e80a90092007400f8a2d00561cd42d590ed07820d441a586bf2596036482480e30be1008602485ab0402008487491070772414c00e801f145a00ac365805504a21bec2f78513264e0e740228025045229e452640558092080401090e920a6007400f8a2d00561b4c36886a700aa074499385131d66311c24280a11bc5015602485ab040200848748b4f003a007c516802b220e0ee4829839d008a009402a847b149a144c11485f50dfa06ac62b807b81a20c8c53640558b56007400f8a2d0056012436986bf0bb20804368873d0e6247b41148a271476290c52582c9002a027426b8dde804b445c80084c502190086024801f0b56088c00e801f145a00ac28b820120a6012435f86d30da21a9c03d81d1046e087410d88170042009496580a107323c74171805501f2015a050ce4f1cc238646a48e5908c200c426b812d21a501ee00e801f145a00ac28b820120a6012436986d1073a01ec0ca81a30432026c050407b84020442024c01d003e28b401580490f4a02ac03883d91e0e44fc1849053233e441c119839d0a2e01ec060835301aa09c402a40aba0a602aa06eca2d073a0114040d0cf00aa3d8496580a5010103062d585350a8a172406040ab81560fdc024801d003e28b401585ab04020d545a780dd03a203641a485f30a26066206ec0ab003a007c516802b00921e941ce804501ba49bc1198a4c81bb16ac29a85450b9203044d4857f0ae6241c0d189a48157012400e801f145a00ac2d582010156074406e90e903420d541a440dd83a20804024801d003e28b4015851700f648cc1a481990a2617c405480d881570804024801d003e28b401585ab073a011405590e901ba0d54113941a8157012400e801f145a00ac03d9233015603160d182270be102ae00f801d145a00ac02487a5015501260628049225903168298049018a012400e801f040205440e893270342144c41784850089054600f839d0402))))) (q (q (q (ReplayFast.packedGroup 6 0x14e4103913f22de11442e842578c063522128c6091acd092601181db8c1235220d9c0e5117d006e00d801882a30f4408ac2011565040e08a81028287041c09b410387ea0e441c38102822b0fdc1c885c30aae0e1c21b84310ed217bc19d86ff039a413c2cc41038722076c0a840eb83f6050a00dc01b013603aa069c39101a503ae01a847d1a1a03b415f87eb0fde1fcc0a28ed10ec21e4c93c8053042206ec7cc8239047a07f41a09039023204ac858894a81a7155c2a081d30b31011e023846e80373d9c206801b236e034c6e4820713ca37a407687ef0ec2014c76d854721c5034e01184f107a601c423e801d17b636941fa8163036637a48b887ed1b823f1c02880eb0a6e163c83f401b881a46dc278802300361acc095849f0c12034c90b8da281a70f4c03883911b8e2f5c1f282bf1be2488420480512569006e011801b02c635f200dc3d3256e18240b18d848033034c00c801b07c616a408a8467028e047c8a287750f0637ac0088102822b17fc6678bab1941006e0f3801981a6103400d8cd11ece328400e8ccf004633145b38b6b003232cc3058609007633341288cca803307fc0118cc500e204d461e83b501b600640c740db803a333c3048ccc809f11846c1404785621e2200dc0d301b6011c0278e4503fe13c41f2803507b244fc08c801b1b32119c8bd918f002209a2027c01d00360ea2023c40d01a6008c06d8047009e04540ff82491b9a04ac0fb839b025e2a72124c13508ee461c15f4115822a0924128c55708ee0fdc024914d049f0edc75785ee849316dc10dc1ff08ee01c4051812f20e245346fd89dd02a60af430f862f1e56152c9b6411583fe16dc0388135187a021408a8019876e0fdc0e985571faa3ebc5a78018822b11dc838811526f9006600c833b0bde0e3c03f86ff08622c6412e863a822b017c1be404f8046013c4788d8c809f013c4788d7b0b4e18240fb8d950c16155c6cd8ec5243a34341088005282d013e01a83e5009e34343f58beb1da2428c7d7404f91e218246ca40478436006e23b8e05057d006623b80190036011c8008b01022a066419a804e81b7036c124801d0bd238e2124ce3b1c8a0e9c89f40db81b617a4124847d002a13c40ff812b03ee14040978a9e849304d4119cc3d076a063a06dc0db057d086e4788d98802707dc00940d381a6086c64680350466348409580231a66007469e8afb0c1237a490e91710c1634ec3f680051a7235042ab87a1047746bc1088ec4846734fc10b8b4524f108a6a408d3e8437086c6598221825a164a10dcdd32419079e5a28fc081a7103404d821b01a634fc30286031a82516c69d40d38436008c6998c8d172a026c12f81fd003a34f44788d0f00e6028c9be813113ba088431b8fd503ce14fc78b8a4101a5086e10d8227842e142a10dc09b20ea334400e8ccf0c16182410d42238c1234ea110c4ab1a75086e669945b199908365118cce8417097c10593410262078c30e8635267e0ad436c831683c7097c26e418f831e518a0ebc47720d907560118d44839f008c6a441c58046385a0e1c39703b21504708859f2236285c8bc41238dca0ae436f400382463da4001852e837b0f3c8579286814b1acc1ac84671bd61dfc3ec87fb014906e60118e5c8363008c6a6414980e205220d7c133030d06b6017914280770fbc26d8461258600ec3fd85a31b0500ee0a78461258604ac3fd88051da21f8c6c18793217e00e404a84bb0b4a05dc01d9243064e09aa0d5c6730719057e835841f0266028c0af41a78236049c6bd41a381464fac0614195a71e06920c4c1891985064e23881398272330c0c7cdfb190a4df20c4c47100e604cc6fd8276830f41c46fd93a502b905c60118d3282db008c72d416597d2330a0a8c7690e1d0526097933f095d050e09692cd0379044618882d0821b17cc0638f2681c33f7c63840d5a6020dd2062c3910aae0fd45a585c2815f418ca3e40a5824a46442464021815e2ac40578021018a354c06a8015068a038427c80a51c45038601080c51aa6388c06a8015024e49243b38ecf0ede1d5c6d6814701b307d463040d58042031462680f9015d0316010801d015e0314386810d002a036427d83450c0a00546b580a58062049c0528078818b008400e84fb018a00541a280d90c0a35ac6e1929d0eda3f240a39374818b007401080af0c0a081463b80a8815f0084386801d09be02bc10380c51ce6175c8cf8ce5003a3a049a78dad023e083c00a86ad09161fec1f8912a818b081c2eb919f0c0a370c8fb8cfc815f1c3426f8021015e03147118e731aa600c4094925f0ede1db43de8fc901aa005435690d308be028c0fa82ec81ab007474087850c0239f2062c021003a0382057c70d0a06137c010801d022200540578143068a2af438480c515aa0a941a9832d1556179c06a8e8082230074010870d0a06137c0708e231d0239cc6a98357269e04a401881490e1218040888e7d29222b520a4c129003a3a043008e7d02921c8c8694149a9222af2088c7110bba17947e240e18c0a035671d8d6b118e3a52010c11115620082052c76d1f924f5c9ba402181c20444010817104020074052809d01aa1bb41a283d509ce1c3434d818881ab0d142738d59024e49243b68fc926ea05140a49420814b1c3400e84e701aa1bb428283d50e1a081434d86dd26ce) (ReplayFast.packedGroup 6 0x1dd48f7428999260a060478cf284d717fc135427d9ece327a13bc3fb197204746534273881e37c2137c0c9118e33d2123c1210791090e230822f99320d5c985420d819233d20f3cc89019232ba0eecc9b006200ac67a415b865e1d22071c3d508e204cc0719382810b01c409792f5010a0ed40ad40db83ea31ea062ce95003a3a4a023c5a7008d027e0fb81ea808b483c0014027834a3462010c3cf0531005e1e788130b860e4400b867506e23be40624003804e011400180db03b9000e01380450042000c664840d03ba0074011809f198907760228027000633240108cd10bfe2ac46674021804e01140108023198900860138045081a000c664802101b601140138c8d081a000c6648021008a009c0018cc9003a333c0fc85a707ca077466584e5029e1dec3ab81e7000a000400381ef237a0abc8a78ca083cf007492b8cce83bb0114013840d0006332400e8ccf0aae2db47ea860b19a6070476284fd0b061f2406f858480433344a428cd1191a2db410683d5040249f429d91db28b2043c6698dd7004101160138003081a01140ee81e70486008c5b9887f04ee337a0f3c003004e01140ee822f003a079c011907b04e508be0018027008a0774117828903cd08be13e80231446323a0f3c02319b907760118cd680ef08449f74045804e000c2068077236a01120a4cde9028e38f43f64077804e000c2068077008a079c00e83e502ca07741f281491bd107764348cac80ef1034013800300ee01120cfc11b126d01de03b90632202340468341658266059203bd06304de182403b414985021fb2022c045003a33cc081813d8c1233c2022c04519e633d4957948a808b17fc67a402780060114013813d033e10340a4801d0046090c72d4149881a090c0119217057504f60018045004e0524a5382c8813f155c1eb83f500e23c1409e91e1028208bc1128fad048e17c41e385b316be0a5c04f857d0e660772164c3e525221fac7688ff7231e48040a28d91243638b212acbcf0125052620691b50291071612a93cd20ad05261e9807102c605248e38119147a2f448b88db70353014412e801880f704740a391ef1c7a1dd2013c0450006009c03d819fa94e071203dd47d26a2008c72e85ff1cb6081c4f2811909ee03b41638bab1b3d009e0228003033e009c03d91c91c62081c1f2820f0bae06a427b8d9101da0b1e0a3916d231d009ea538026833f103416391b5033d09a605e8d24833f067c6378e9f227e04648b882691d29067e7de83d303fe471c0cf82ac858f46d47de803e8577182472c4045a0ea011400182bb1a6e0f946f487eb1da23fdc8c78514857f18246af42bb881a0aeca3e840d0576040c00e82bf058e17a46b442c78c1217a46b342bf879e007423582bf058e2edc07683e509ee107c835825d096a3fdc3bc8fc902ea183483f81191aee1b0425242c78c120afe1e78baf07ca37a43f58ed1231e0ddc12e82ff1a310aee0ea801d020615846af42b5855e0d1a070c0e10e910116022800320ea34dc69f94810bfe34f43028d410da232fa151c0231a95096e3018e58808b000c12d8045056a41d415142b5a0ea0a92022c1d526a200b40118e5d144616a410b86031cb6212c72c82010a8e074c1e881f5197e49f43138ddf0da601142d68e0a84b7000c83a825a855b180c74c425b881a0ab412d84b2855b0ab4256906322024b12156cba902a23582152c0230bfe3532151c0230512352a150c5ff1ad5096e2ff860920c635c20d5c6750355038638589910da60c52023c11f08ce07dc023401ba0fe1b3a00cd01720fe108c070921e8007006400d800304b509ce3048cda84b709cc12d802305423d9c65142a1803a33745b88b6f07a62ddc65a827b19b20a7623b83f708a909ee305803a84b7008c9af827319be096c13bc5ff19b9096e12d827a84e7008c139801d19ba3c2c13b42839ba64bf213ec02319bd09ee3018cda84e709dc04d802319be06dc13942778046323a139ca2319b9000e00d8003003109b681287832756482a0f3c01d04ed000e20681e70006058c1f2826d04f6040c00e827d0c1209cc0098caa84fb09b40a4c3f507a604bc9e78e0f08aa022c21183c708ee08945a785f30aba052213dc01d08fa09ec5bb82b284f7007423e82b3003a04dc09583f507a6383c22a840908be468a136c26d0c12340c1c884f1093e058c660426d87ca09b445e8cae84db2eac68342279db61014a384003881a079c13e826d04f60a7408182830c1213c409483e5044e32ac2338b5b028e000400185c121a5089e0818226850711f414182b2853b026c13e826d1a0e18243058d0328b6342a145c5b9009d09ee136827a85072e14083428183f2409421683c900f909f6136827d04f508c6118943684fb0884139427b993609de081827084e704dc6608609020632f2138cc9904df182464b426d803a09b49578d03003a183468586d328e109b600e84f119820f9464d81f51f024bf20f3c1e707a6103413692b71a0109b61368bab04d23d9c5b0426da55e180c67c8a371da2361c67c42279702041a0f3c22703cd09ae0b78cfa83cf521c957902882c311dc0b0401b83ce006a0b0c3d10082150c0b0921e84d3081c1e9807107e601042a18423083644bc8cc85d284cb3f1ca1b419f8a8e3b6c05e9241033e3c44559888f1d6d097620d8dd684b7)) (q (ReplayFast.packedGroup 6 0x7c01f800d0022000c87d812900860e4c753908108123b241d880630711010665d80028023004487d80028023003400f803f002204a4278800300860e4c7cd80e50c063a8c844814f27390046001801f19750036001801f07ca015401f80330726010c0d5800d1ad635d48c983d108124084299921f161a2fb457f8d1d02560ae4697400d803e000c02a84f107ca00fc019800d00060e4c1e890210a66464c204911f0066010c0d5921f0c06359c2308bdd1f8e37d409588d5057234aa006c0030726010c0d58d692112053c3c5860302de35bc006801103be3b1c8bd806d084e346c072813517e205d41d8812b09623b2200fc003007e010400f90fb1d3d007e01f8041003e02ec0f98282803f0fcc001805500660e4c02181ab07ca35d400f81671a1a2fb468e4041811e01041f18003007e43ec05d81f303fa16a410b914124d502c600290e68083000c1c9804307e60e242188fa900aa00fc01981ab00823582047c00300aa00fc87d80bb03e607f404791410b15023e001839300863e6c87d83f30712109c27b86030b52085c6b780b106ba1fdc0be94148083447c1e88f332042010477a8217128500fe0478003027232ec01f4139811e17fc001813d197607e409c413d800632ec02a8550827304a497e87670eda18243d1828b1d4901561c98099104a0154955413580860e4c629408f80060e4c02183f30712109c04785ff026a358c27b80bb03fa37f4133876b0fca02c43048e9a826b04d42ff80bb03e607f4284858a826b000c04785ff09ee0e4c02183f30712109c05d81fd1a5e18246b88e110162102413287f68177000c1c9804307e607447cd80db0a824b740cc80bb063e0ee476440db87264f8c1ba40b1872607642a08e1128de167c2048458811f0e4c02183f31f5201c441292ab048201b405c80b1031a3e42022c0b906e100de10493850276097c0c2835f034100ae12e83b508ea0062001c003005601140a08036808b011409a808f027a00ac06d8de90fda1f342254135811e0f94022814902720fe43f6802b01b60d5c8dc845f26c204d40c7414987ca13a41fc87ed02920f9427483f90fda1f34015844b01b505263e68fc7011e036c1f2804506ae2cfc0c883e9028a37ac90d8caa811f01140478cf304fa01140478cf301b60554159413989ca13c467740e188e201cc09980a31bf62774a498f6d270e0a1a047c02b041e00de0158045000600dc06d80e1011e325427283e1045e117c23481391911023e0708031011e09dc67d87ed07c2139481287cd1f0649240f982d481c303845ae80f881c31b74102801d1f4e1fb45868cfd07c618141fc816919fd036e01b802b008a000c06d80e119263254278824281c3000c022802b006e036c14488c70005036e28080db1926103c64a801d19360814302830b15fe32743538119069e038206dc031003a052467a860501b505260188df302520f8c0ee40db99de33dca3b8d8a806f00ac0228003006e036c07483e51bd21fb43f587cd1da25134000809123de05140a440db803a036c64d8de90fd63b448a28145028e05266618c8881b700740658acb03c900de0228003005600dc14480e9060e2cfc16d8c88806f007401b847728c6051459f820d192500de00e80371926329c1238cf4806f00740f38467023e0a3a015c02b01b600dc0a440db804601140018273003a036c139814900560114001801d04de09c41fa8557229e093c1354277811e0b4a139c023008a000c139935f191e104c65a4273808a09cc13b8cc10502005213bc003008a09cc13b8c9b192a0a060a78fdb228909de0939249204a1fb40648b0d19f909ce0a4802b008a000c13980e9290e326a139c3f307aa09ae238813306010986158821b828e132c3ba91ef0016002481781ee82b711ac1fb852709fa07043e486fb086e10c40ab92f302b5052601594a704360074022800304ee00741378c89193204740a4421b8006011410d8c9f19163304123d29d028e451c3b3421b8436322464d811d02030ac40a381008437091c92487671d9e1dbc3ab81e703ea021a06dcc8f011e3372015c0450006098401580db0046335c135801d19e632e4097821b19de182467885a703ee37a47cc87ed00161e840f5941f238d086e1fa801d06c611dc8a68455076e3abc7d2821a84d733d45d582ba81b700ac13080450006036c13584f105024dec1f2812b06ae09cc929814509261fb2140c01d04fb4d2c67d426b800609840158155a436051459f40db808a000c06d815504d6341c6608b89170e09ec67e426b86ae09aa041c083154d05560018261005611dc90d914d02aa0af490d812f01460d8c77d915484e713c48f587ed0fe61f343c9817501ca4dfc204836700022d1a06dc261175600ae02280030056324c06d801d0501036e6498cb901b633d2015c045000600ac00e827304ef03a46454273803a04ac1378273193109be00e80e884870f84121402b808a000c015826f191500ae0018045025613c47f88c9b042e00aa130c04504fa329c65c82b104ee0f940a3810119ea007467981f700f6002c0048260820316a410b9145001f1dd43c187a1001e040215dc5ff19e509f6022827700060aec00e82b304fa09ce35983e504e509f6022827c8577000c02282771ece32bc10b84f10057494c3f58ed124f2000401542999bd6) (q (ReplayFast.packedGroup 6 0x9e0868027026a018c27b800302720fcc5f8946f07ca109c07292e6827313dc011800d00060f948f58f67081e1fb46888fc708ee02eca1b8d22826b13dc00181d1021a04d492987ed0f9a04e414a940c82731f347e3800d081e0fa4a1b8a04826b009c15f40638046018a086c0230006003469980db020748fc22140db801a088a05dc13103c5018e0018d45247e12ca013c0032396018c00180bb247e010c0e8800d0c1237a42d387ed0f061e840448a0503ee05ac68c80272422453a05dc0bb00c6000c1fb803300462e746f487ed0fd61e0c3d087cd04921604691816b03ee344403b8cc3014609ac099815304220edc82f810c8177000c031800d009648fc111408fa3de3472031c0630282018c006800303a217fc69f8de90fda1f342c08089827e0df2031c0032396018c001804307e6098c01985ff1a5e13dc6f487ed0fde1e0c3d087e50aa62fc4a37842701ca115c0b5840901c2347203bced11de24f8493c40638006018c04c82a480c7000c15291ab07ae02248e981f3023217fc01185a71b4e0f9410d82b11bcd012e0068170804304fc0104041879e092a01fc1191bf6252a00ac07107a606a2006c03f08fa00540208003049a003400e80630726010c91f83f51fba06ac7d4842703a23e6c072812909e2379402581fd01b6152453d80bb0a0e01dc7518431003611d437f84cd028a05d43c6810704da371203bc00300c60e4c02080431f3600347ee803f08fa093402581d103560fd47d481fd247e036c2a48a7b0176141c00a801d09e204a41f28d0d0ace2fb456081311b95018e025800d003a00540118c3f07ca00fc6868bed020e3692025c00d003a0054020803f044204da01fc00303a2003400a8041049a00741f2804b0726010c0d5803f1bd21fb4812841d011a01f40a381f5028636ea025c04100460f9400a800d003a396c0318de8802b182400a804100060934006804b011e11f40e881fd00ee0e4c021923f07ea3f740d58f1f1f52036c28b854914f607e405d8507025213c43058c1316362bb435792a0817715741a780bb27fd01de00a81fd00060744047804100460f9430485a703f24bf43b787670eae3b447678e650206070c2a093ff00ee4c9a081cc3b020e368a047c609002a000c126800d03a207f40478393008648fc1fa8fdd03563c7c7d4918b01b615742a48a7b0c163a741a7839f017717b43a5813505e9023e0118609002a023ca3f8e58811f000c0e8844f002901b60a393f4802b1824020807500060034036923f003a0e4c0218fdd07ea40ac05d803f084e0f9408184f102524bf46f2876f0ece1db400a87571da23b3c7e48e651b0a3e6c0728175028a023a096d24f02fa0692081c003072604b4359807d0ede1db42d388230f46171427485170302123a05dc609001a01b40018043072648fc0208075003a40ac7cd80e5231637e413381270ede1d9c3b687571d9e3f240438db9252e48fc0218145029e3a44047c19503ad01b6304802300da0104001800d011e378c1cb81c305e615040508e11257e089420483b721022dfc00a408f80820f9425f806d80da010401184c31bbd01b6001804100463fe430484c31bc5010600180bb00820934006801d011e01b408182a280db003400e806d000602ec020808f1ac213a412681390726010c1fa8fdd1f52109c2ae8de90fd61fbc7aa87e51ad210c409e915f08b504f600e8bb70cee4ca46bb834f0d860bd209cc00d003a000c05d80410546023e05d947f000602ec020806d049a00340e88609175e073c1c9804307ea3f7478f8fa901ae1574047839f069e08742f681b505562ae43a581358d8610c428040bb8006381c0e8800d00da093400e84f70176358409b8bb702560a8c1f28393008648fc1fa87251fba3c7c6b7842701ca035c686860d0fd61fbc3f98bed1aee3d543f287931a363c246b4845708b605d437d84090cee05143a38ec926f20edc87b40bb8006381c036824d001a02ec08185410142075495f81c305e60edc112802316fe2e5c5cd8d2304f6351a05dc0031c0e01b427b800d03a2093415f82490726010c3928fdd1e3e06ac21380e501ae02ec6958de90b4e1fac3f7804f0fca005422b845b081219e4764814b076e373c33d82868177000c703806d057e09241c984f707ca04ac3598d0d1be21fb420483750a2e07dc41040b196fe19ec58c81cb01e63c7a047c6090a5101b6001918b00063fe400180232396003400e81db1a9501561288d68801b0154006403fa316000a006c023007e0034001806d1ff2462c735406d807e008c001800d23164f6201fc023007e0156880800c807f015401f93bc80c7000c0e8844f026e049c721808c80ab000c7fc800c807f000c8c5800d801a00fc0dc800d007e000c01180551a8a288c72d911f04b5015601f800d0046000c8cf85ff1cb5010604c9474807f00fc006804100aa008c6f3812b07ca089a02ac041007e00340118c4301010106006803f0006467c020812907c6089a020c0230006447c12b403f807e13c40068003004639bc0208d4d01323bfc1018de7093e0e5ca044041801a008c1f284bf1bce1824a3f8e6a807f003400185ff0c0600fc0118b691cd100fe30185ff07c6003400180231a9639a400fc5a9042e02840f98011a5fa02c4425400d800643ec006801f007e3a7c02082ac801b) (ReplayFast.packedGroup 6 0x68c6618dd9028a049c0464023801a001c00e804b007e008c1f28e1d006201dc6f492d70fda07d43e6944d1bcd00fe0018007233e01540258007003a003401f8d3e80ab001c001919f001a001c00e804b000634fc6b881d10402015402180571ac6103c6f48f670fda34743e681a506ca3c44047c517015a068202bc055001a012c003801d1a7e2eec1f280331bd21fb43f587cd1da2015c28b836506d2102400080e1011d015e003801d009608046b8945923490156003804b003a06c2025c0550192012a02ac003000e467c025805500d20f946f4821700ad01a60038033001a000c094812712c630541058dd080af1fb43f590251da23b8403c40559bd2012c003820107ca00343f687eb0f423b440cf85a9042e45145b18093028a07d40058cc31af607c436e813f26ed012e0258055007f001c100853b244a32fc353800303a2033c0e38b7d1906467c1f284f70f0a01a41ca946f00ae1e0405b803f23be2b02034c02303aa348c207844080ab01540258003000e467c1f284f707f21fac768860300d2114a056d3170909015600382010006467c0e883e50c06443c27b932707f205f43f685a9042e1e84a0681f11a560abc158914f1a31012e00382010006467c0e88033001a2e540258055190614ec65f8b7d072a51bc8748d37038e02dc3c09225053e2fc427891df265e035c7bc8237050e211c884803f0936348202ac003000e467c02a40ab81ca01b203bc023000e00749258e5c80d300048be405780060e54021803303c245745704055800e00740068228800f015407480068013097c567813f0b35001e00180070046002402b856b00d23d9c03b809903fe23cc5f78da480ef000c00380230012015c2b580691a1a1fac768805505460bbc91f800122fa35d2034cd61013201da02bc00900060744003800d00ae01a47b380371a360246098837c80d300dc6b040578006015c021800907ca0154003813700d213c40958d0d0fda1fcc7e3879301221404055809903fe41dc51480e502f6103c1708df0815741746b44091800e04dc00180090216015c001804307e6098c25483e500d234343f58ed100721fb43e68f67000e04dc095800903a201540198bb1176a0bbc6b78d1b081e0a3c59f80010c1a105403980a306ca118c2328145029a49e46bb89dd0a2e146c403865103ae084c10b8f0910aa1d4475786ef06862bd2034c007026e00240018d6117ca046409780691b76040424180c480af000c003800d045a0a8a004c3e500060154003803308fa015c8e58bb709ee37a425a87ed0fd61fcc3c187cd1da21e4c048800100120d9c20480e101565134172907328dd02ae00191cb000e346c0e8800d011204dc172928a80ef396c4798e9880af000c003816d23960a8a02ac007001a015469e80030046386c0e880771c62015c72380ab026e14b41cf40ab801a001c03b8e3100aa088469e40779bd2000c003800d03a2015469e83e50066128c153808c80af00340018da9247e0c1202ac003001a001c1f280990046386c02184f700aa47ac5f281ff03a241dc3f98119047e03943c993f880ab001c006800301324b8a013c0730345001e01380e9004e01540018007247e51bc0728043072a06ac0e8885b07ca003427b80f1015a288c71d81f9029e02ac3bd8d990c161d5c03980a31c92015c4ee8b8f1e1208443c6942d00ee3762056c00300aa001ca37802710b603c491f84f701ca010c1ca81ab07ca01d400683f317e20e2c218855b0aaa288c0fc860b1c922c441ed8e3325fa04a43b3876d1da23b3c7e48e6502ea36640a290130b6a4de2003c02703f2169c27b800303a20f940068de91f061fb43f580050002001c81287a11da207bc048906500fa0abc0a2845f0232044c1be81a680ef13dc001812701ba05d202bc05700ee1d9a02ac02701d2009c27b802307ca00341fc87ed085a21446c64027815a009c02a84e5029e000c04c919d07ae07fc2808a1b17de056202ac02700aa02b4001919d07ae026447980231cae02e47b38da081730a4400140ad815a015405c80db0006077ca1184ce81b717fc01180ff172e2e6c69180db04f6351207fc14f0006139491f946f1a5e03946f484cf1f321fb43f985bf00161e843c9817902ea0b2c92740db8046348c2678f99161a16fc00587ed09061e8492793db1a2102e6013800300aa008c6a3923f054102b602a800d0006040c0254055804e02b402a86090172000c5f281ff0132433428b84ce8173000c8ce83d717ca026474888d10046398402190770a0202e452a40558006216c056802707ca182402a81cf0b4e053c5d783571f322c3459f80010fda1fac6af87cd26aa0d9c68c840901c102b601380ff01b602b40018043001a02641f284f70a022f940ff9077023228a407283f90fda1fcc7e38793021a04d42e08252826b000c04c800d1ece02146c9410da2e638b207fc02701b602b40018099001a0e642f140ada396000a013c0ad004d01be0ff8be5013201ba056c003013220cc1da83b117ca07fc0388bef00cb074442d8527219a02cc11f8239065a019483b80ad061e02e407f410b83fe2fbc034c003013200340ff8be5058a01bc1cc804320ee20cc1d8826303a201c442d90cd016e02cc05680b90a1e4b4c31c854b23ba187c160864306960cbc19885070215018e10e80690431)))) (q (q (ReplayFast.packedGroup 6 0x294019800b006a0fc42d180ed01ea13b46f6800d027204bc10b80930eea1ddc8e387a10ec20ed48a682af03da07c40fb800502fa02749e8804c81eb002c07680a5006607fc8f0816d005e06b47af819f028a051c90d810c814b00cc00583f1014a03b40b1809d016a13b4095800d008a45c409b8145243606e205ad4a7034d029601983d300160fc407680a509da003490b91c7025e17ec09e40a582c6027400583d3006a0fc40ff91c723c204bc03d810c806707bc011800b0066027e6f68054812f041c9be828504ea03d202fc4771d624de2019c3f10016008c07684ed001a168c01a803f03c6041c04e812b22e201140ca814526f20abc10b81f7006501168b68ff6801f2b1c0228a72801b047c163400b80160034007809700be2eac183810280bf025c276840f07e2176c0e585a304e2040c09790ab238e0ed490c8dfb013e02749be805f1fda3fa410f942c813f0514276840f04e2040c05181cb0442015c114847d01fa0d8c1ab82c5025650dc35991950ff61ffc40281911da21f3c3c9915502a6025401c83e902ee3bec7898c571d962a5204bc4ed03fe467c04c8be502320c1c09793a9026e433404e86b30a2e48b2007c00d0016025c8cf800e812f07fc8f08076801f07fc1f8809923962f940d38119025e4ea4086809d219a051c71e821703ee145c3ba93f3012e1f2c0008368801b002c1f8802303ca103c27681d1001a027c5be8cbf0f0a1a9c04e85a9042e04ac007848f05521fec05b8ed128de3b64062409f801a08040f281d1004613b4005840f08fa00fc07e83630bb6012c18381e3031e0274095809f008606940be8f110b52085c052808f06c902963e987d10eae1e8c0f581f105ae123a04fc0230256012c27685db018a0e643c392e90a9e09bc58b87d916763f1c05e848f05ce2c92006c1e503a2008c276800b081e11f401f80fd06c60fc40f785a304e2078c039800d0146027c0628043034a4fac0be8217014a027405d940d0a7e4cfa052d43703ee51cc401409f87e2008c276800b081e07bc2d1827103c611f40f28363272e065423b80bb013a50dc40187ff0eae1f3c1b38005042e027a005c3f102a2002c02a818d03fe082c8cf809917ca09945f78171275204640b781390b46029404e400b82a2074c1f892170a8251fc01181e5257e027405084ed223e0e5c2d48217076a07cc0f78e11008e102405a81e3286e200c3fd87571da246bc0f6800b055e310404b415187e2054402a818d03fe082c8cf81d117de05c401b824f027105461f8815103ca07fc8f081631f2201dc04e812f0206051c11f821707563b3404a4151881a381c0a84271823e051c86c938884df153c5614267838e011c080420b9c0e472c0b640a5807a02920c7c08104150486098818e81b3048406c415f80e6057a132c09911e501fe13f807e84c304ac176425ba04a171a12bc3570fbd094e0fd8f8a84a3085c3b9424f802602720a8c03f02a20032126c0cb02d9092e065815482cf18040b3420f805e083a08ec11d0271092608e8102841f051c7af4023804606c20c1c4f9266d047608e82608047008c1f8818303ca00d412180af1fee429c02a418380460fc4107803f03be320c0f785a3049203141ca946f0086373c0788183042e003c0fe825f281a4b4c29f8531001109261218ff9190607bc2d18055042e49d43ba87830f421f342c0809d03ee05ac0f693db03c5091e054809c848705140a38cc303c5008e1f8803f0046003410085a9042e02a41ea800f08e209ac09980a322660fcc243400f813a078c11681470562003c04a4183834a330c8a7818325c9044612189fa8007000c0884243800615c211fc003200508e60018480845f000c414422d800618a2114c00316e9089e0018e8a8447000c743422180062dea10ec0031799086e0018c588433000c625409d80060272107c003174108360018b9e8413000c6ac420580062e8a0f7c0031aad079e0018c5c83cb000c64841e38006344a0f0c0031ab507760018c6283b7000c62f41d5800618420e7c0031d09072e0018ce8838f000c72841b9800639fa0dac0031d1906c60018d50834f000c73b41a3800639d20d0c0031cf5067e0018e72832b000c6a94191800633920c6c003198d06060018c0a82f3000c60741718006389a0b7c0031c2905b60018e2082d3000c7114167800638aa0aac0031c4905360018c108297000c714414980063a020a1c00319d505060018e78827b000c6d741398006363a09bc0031b6104d60018db28227000c6d6410d800636aa085c0031b69040e0018ca48203000c6ce40ff8006339a06ec00318a1036e0018e5281af000c72640cf80063352064c0031c9d03160018d428173000c72540ad800630c2046c0031ca901de0018ce280d3000c676405780062de202ac0031a69012e0018d54807f000c5d24033a8d2024a011c0031aaa43946a1400d80063e52003c5170765000e01f804b07ca001c00e80030046010c00688c7006613dc9298f890fda067c20490251b7a4d0428492488067000c0118043001a00fc018804b07ca001c019801d1bd21fb40cf90250f9a4924834944d024e102460080e11b11003601f807500960f940038033003a00340018c291bd21fb40cf90251b320154034820b05e201f202ac04b000e007400683e5007e067c6cc80731852) (q (ReplayFast.packedGroup 6 0x41c2278218809b0b14093807d0ece15bc3eb8ed1009a02e41fb8477037d0286051807303a20e4c8c5804307ea06ac78f89dd0346373c0d293eb1f52041c07280f103f2169c0be809d050e2c64093807d20b21dbc3b688231f9202842e285790a2e15ec06a8afc81430abc35582cd034205cc2b18f09028a0cfa046c05d03a213b409480a1014a023404e81fb00210236083940d02624d04339866f06de1282008d2fd0eda1e8c3b387d7025203ac5c892c3207e50dc1d686070ada145c20484a71fd6035c04683b705260042052c393008606ac083809d03f601ac77592fc814304a427680a301ba041c0fc85a7013a4bf40758b910ede1d9c3b683a508be1ef43eb8fc90f460044130806b045e0e4c25380c880bb0744000822300ba04d404f8141089e462c04e80db03f600a204fc147000213b407d826d01b61e340558f1e80bb00040ed8107013a027c0a08f9d083e057c02e8f6c813f07ec093807d0eda1e8c3b387d7000213b40358b91072615b425380da812f040416f811280f301a4206800100f2089c10d8171011f077c1798541079a070a03cc069081a000403c814b247e05bc1ac83eb03f200a409c80a3010205b40998cc31ffa1122040c1f9005204e405185a7007a0fac000814b09da04a497e8011092a3d643b787670eda05a40a287bd0fae3f241fb847728c64de404e8eaf04c22e44268822f070101e60ec82f31ff20e5c2a0940d03160274050812703f6089403e81c30eda0f143d1814100d7049c2768231172101a603a809b081a01ac03a809b00f206340e580ff03f201a4a3e83a1019e01dc51384ed02524bf40fe8767013a1f5c0bf8b9080d3169c0fc8221010201dc20f906b06ee059429b810308da046c03e876f0ece208c74181bd032213f43038068810300040a185a703f20884114805700ea026c23e84ed02524bf43b787670eda1d5c0278fc90f46064404080e501ce03bc04784090822102c04a809d03fa097c4378a27254a0db40d4409583f24bf43b687a30252169c075903f17221194008851904260852047d389286e040c04b809c8103088401583f502ea01b40a2808f020501e60768081005a025410d91632166069c3af841f28fa40940708079023604da04ac0ed1f19023e03980a3022e518c02f81a9055e141c1db829303d901ae00081d300d6050c0c681cb01a602bca3f80cf00ee02740fc944b0b4e0fac7ac84950d66092497e8011028a06440518477022e1dbc10882af0f7a5072035c0ed00d602067c6817080d702bca3f809d00d6458c0d3406b81da094a013ca6f04d5007e1ab9044801741240134005823e04a40f14001801601ac000801f031a03a41008221000a2e34123406b800a44040354005803e00040058005031a3fbc03b4005810215ac13c801f0002002c03a8221013601dc03582011db6001420485a9210234a40c8810307e601cc0b040818102007c000800b00ea026c07f806b072206da040d0f900d7007c00080b50395007e00580ed07e20942003c4f909da0682002c0ff0bb60a6c067400183a2002c000812909da001c00f800500d60e545708081011e14ec5be8cbf016e1e0406891df0e7e4ac411b809d2212126a047c00b025205c42078b8d06d6508c04e408183e608043a7817080d7002c0038001003e00142b581d107e2176c05282010a7632fc9938627030a15a42cb80d12562085c04e85a903ea004200fc3f1003d001e0008007016a11f442d800b07e23fbc04f814d042e16a40088d2903ea04e40c7809c800f0004276800b07e20014035800701ba073c2d48217002207d4040809c80d707441f890fb1e3e086c07285a9042e02b409b801103ea008e083809c800f00140058001025207442ed90e5038e080469285471db61e1c98b80bd0ea90016000808f0015000600580010ad60014126800b000200142b58c83016a0292002c3f1223e3fe400281a68003002c000824b0002002c2ed80b5013e001c0b68b8d21ca027405c80230c020682011c04302da08040e886d3108e4ffc0118ff50a8a14d49239149071e046c9b193410219001e00580b5013e080442d81d10bb6439403580950152030404e86dd1f4e1fdc0038119281a0dfc12f8acf207650942a2853508124b4c07280f1030607742cd4007800e4522060cb8d001502a602183d50402074403a86d12266516401193670baa098c8a485af01f20464890822c812b002c05a809f012a0274100814d015102b60a3918d00d902562d4800b016a027c1f881f5023a059c039814d0402216c368913301c501ae00580b5013e08041f885db02de1e1c056806b042e2e3404e86dd1f4e1dd404a814701860402000c00b0002068c06e918b0182085c06481cf1db228ac0fc93fb0ee9000600583f10196085c96d80b921f600040d340cba31602d410b92db038e02b406040b580160fc4002c217000328ac0fc800500020952052c0cb02e1027e0748170811f085c51581f9000a1eb497e404d817209140cf4033819200a409e40238ad6145c0f4808e80170fc4005803301da0134011820723c2175c04f84ed1bda003409c409f81da05b4107810c80470134005809f004501360198edb009a081c7c8800b01da00d41f8821701261ddc3b08053037609a2026c03307a218cc01f811480670294019800b009a05c46f680b4809b) (ReplayFast.packedGroup 6 0x28c23b812f235a2a9a006c13b0406022c1da8ded0442072c1b183070206486c8a68dfb02a60abc2d3937d04be00340e68fe9051a0664a1687d302fa08448eb40059bda0792001c011000600140d88e0702d900160018011000a07bc7038170800b13b400180050132004c7038085275204e4023809c802713b40008e070026052a00cc2af08ee4532009c099275202741fb80470272028c23b92f5025e486c8a683b71bf6054c75785d91e6a3beca498f2a800f011c09a40058022000c2768001041201540038501032a053c1f79397018a0e4c0218fdd084e28944048fc700264b0c201809d02423e6c0f1800501ca3f5a009c3930876037c57340078022216c0008209007e023c00a8007004609741db85b30031001e00082090df6169c0e883f7007e13b406283eb000e0f0c04e812b0d6607dc00981e300e6028c23b806314c2009401985ef0a261314841819c80670edc2d985b1243e3faa012c51706da14dc2a4882100a23ee43ec9284800f00f41f5835907ee00fc003871f05320f2c1db85b103c6487c0518feb06e2018402c802480470e4c0218fdd086e02c200ac04b001f181c0f040038006069c001801103de05c40e580ed006a0f4c000822709da46fc09b8b77013a04ac2fb829d0371003623b937d28c62a4404840078b661562001c011081a00cc0038055001e05b4276818d01da053400180150276080c04583b5004605bc1f5800d0272486c6fd815318ae00da011c18d02da13b40078003002a04ec1d180ed004604e40a3811f150229947b98844804704ec101808b076a0e8c0a6921b014637ec8aa833d0c6a3c3c9984003801e05b4276818d01da0534001816f07d62e9c09c8477243604bc0518dfb002a45540a981cd0406022c9e9825f281a0edc75e83190cc21c7c091400387ee05b40a6855700fe005409d82032752022c1db90bd1f5e17bc19d822b16321bfc12c800306320b0c091865d2009005604e812b0d66011c0fb813908ee0a7409780a3097a46b4041400f82da13b40c680ed02d20fbc8b8800d023204ac09c82330139001e008803b0046005401d801101da003c05c81b107d60f4c0b1829d0472043460b82c70eee134c00387db2559003e07680150076103400884ed00720e84022807107a601449558163013a0a7411c8f130d66003a022c03f0136031452585070e3e0edc2d984b68073005401d8011242e031427680ed07d600340f1809b07ee074ca3f809d0b4e07dc09586b3009e01140268211028a141c41b823d15124de200ac03b081a00440698015004701dc0f284ed07a6058c04e829d008e040a00ac0230362086400a402380460f4c0248119007101261e984ed01da058c04e829d0092051c97b81248093087400a4023809600fc024812b00460012024c4ed01da01243c781e2809300fc083809b07ee02743598049076e07dc2d3804d0a0e2dfc108804f207e200c3ff88230ec217142bd8052809f00d40228093028a1dd40eb87a11fa101364fc8a0b14b2017c05b81091fd228d2024c073007e06a201dc0110a020124026807703ca08a402b814f02c6027409592c300761ff4223404da2e2046402691b303610136900877522e204641f784e108c204ac04e8b590136221c8dc4049832a067c0c884ed01da46dc8df81128073022c0958203013900ce000814b028608240a080ed09da00cc06d83eb05be00340a4813516ee02740959047008900ce27680ed000200cc0a48039237e04d201cc3f307a60122019c3d322e204648e3402d80a211c40398b5f211500ae0169014802303a40084029834648fc05c401b8002027c09a401180d21034008817103a2006c09b811b028e00a40d3918b089e071c04e8c17056207d4082402989da03ec04681c701ca3c7a00dc21b020e006c2b781a680370004113821b020e02740fa92fd0ede1d9c3b687bd1f92006c10d8107013a028c03981d10726010c1fa89dd1eaa3c7c6e781b901e200ac0d4828704c20edc33d81b48037071c16f81b908ee006a008c07900d201d400881d103f200a409c811b00fa1dbc3b387571d9e021c04e808903fa097ca0692d502da4e440c284ed1e1e06cc046402980d201e400881f903a205540a6840d0146024404e812700fa1dbc3ab802902da04cc8a7847120be37ec1579049025900a60fc812700fa1db43d1876b0fca1d9c76885a702f20604276808101d6013c5c8903f286e15e423284630a32147c01c84c7012a1fd4077842f08b5006e094847d07ee4bf47ac8767028a1f5c9349283232e141a008c40d03a201740268011003607e4019844f021a00a405c403380ea0274116807d0ede1d9c41187571d9e021c0868101012e41ac2d3851709121714355810a803707441c9918b008606ac78f8dcf021a0394078811b028e07e458c807d0ede1d9c3b687571d9e3f2406c806d013a0e7c003401180ba006c0fc812909da01740e892fd006600443b7876d013a1d5c7e487a303fa097ca0692d525a6145c78e817d18261aa4035806d27120394204879080d7025c11d810a803704a427681d10726010c1fa81ab1e3e1c947ee8dcf01ca03c4213828716324544046811303f2097438092fd0eda3f243d1817502f601ac0a28341013a0cfc0fe82b7003502360a3826d0f1a01b2026c05d03a2103404680a1014a02740fd804c814b))) (q (ReplayFast.packedGroup 5 0xf2c1db815a801b012c0f7803f001e330c0a980a3026613f400683b716fe161492d8b18801b01cc1fb802c800f004400181ef001a031491f8006801b06548e1906708d21f640f187a1032606248a7809d02fa0ad2003c01103de012c0078011009600fc00280fd06c6000c00684710266330c8a78187000e37ec62d815d0922108420c8499014e1a1c3a281851e450036002801103de012c290819507de13840018243007e03f41ab81e302b211a48e080c507ea004c40484b92796109c3758d2d0b4e4e0412b809d081204fc36a8a99052e0032009d39b03dd001e03984710266028c66181871bf6316c2108419190a41243438d7f017e13141cc830f08f5001600194a7000600440038055083e462c0628005032a470c22f8469035e078a002cff9231607bc1fb8013002a0f3c00240159ff20052009c3cf004d00160e080410f92001462740078006004420681e500aa00fc04d824301da51f41fa8165000e06540ac917110ce00841164007802e059483583cf013600fc12e8007141a004c028850d02b607145e19041013a4a6c331819680273dd4433400793ea217c7b9815b0d120442002c0df02ae10f403186228007000c07e80110002001c0a0800503620d8c148810d028e02649d4809d0432069c038801303a207fc5f2806f219a02cc1cc81f70562010c4ee907727d603c4079854b16320a1c30f8235065e0b0457140138472043404e809900e20d5c2b5802907d60f9c0cf83af07ee117c0ff806517c9001e008800301fa001400080130032089c04c84ed00024ea414880070139006600c8291060e04da00cc40f09da02649d4809d286e1ffc3e783e90fca1fec3eb812b0d660c1c916851700320a4409e401981324ea404e84ed03be48fc00c85970a9a129c14882668033026433b845d01ca019c0ff90008027004400082090006103c00880fd000a0d8c1ed81ef002606541f78461272e031491f804b0a42169c12b4013881e13b41b1830703c60bf423b85a10026012c1f487d10f4650dc05d809c80270c1c0f184770ad648fc06283eb060e078c051820d040a103c27680010026027409586b3286e07dc00f922d1006201423284630a4a14743de87930eb6098441381d480270d8c05d400d963217d2002c0050362003403b81ad033d00360d38077006a4b24017875f0f061e843e68eef06d20d9c0d185170812074c0ff93c1033602740fb808702fa043400c924e800b0d5c6f6840f000a00340e5819107de004c04e812b0b4e4652009c13b0406022c1da8ded060e0484081400d881e37b427681cb001a027409586b3286e200c3fd81ff0eae3b3c0b581f70206) (q (ReplayFast.packedGroup 4 0x3409480db03ce076c0028edb013a07d47ac81d1028a349405e90708027003c0058003001200460008209029205049cb908101b610248c9400f80064404005400d87a203da005c0090016000c00082090296050c6f692a3005605043af812704b61b7404e400b80160024000820902963fbc0a0400b8012000c00083d5001a002c1ee83bf1986051423882090296049c0188ed3007a036c8099099035d003600480030002002c099847f08e245a46fd8cc3229e028c1df807303b6027436d81c90572496c26084192092321431d80bf0a1e0be4848400b88e2000c1ea800900e6000417b8133019a11fc0ed810e801300740014005814601cc2c6825f26fa14dc0c2805b0339000e00194a70009001e0008143035a0522002c0050022000410440058006529c0028003002207bc121800703ca026c01a80ed259200bc7c7875f0eba0fac3e68ed1018a3bbc1b48a710096145c108855703a616042cb823d092e17c2003c003002207bc01f800501fa001c00681df247e03141f5803d0016078c7ea800900f60272004c13f06fe097c0fe9425084240ec96980f10011002e1fb846b007e04cc6618dfb02a6002c8a780a3026600fc1358eaf076e17d482f8b188017028c099925b0015003602581ef001a003c1fb81c10f92037c0ab80c700c6) (ReplayFast.packedGroup 3 0x580030012001400081350282003c0a140038006467c00580070006002400283d1000204d410481410022006c07d80db07261e7c1f9824125b1002e00391010005001e004800d000e002a007c0ed09da46fa003c0031562001a006c007233e000a003c007001200140018001026a052c1048147023649243b787670eda1d5c76787a31bde05041ea846b01b2027409f86dd21321292003c003000a0024000800d233e0004003814a801b082409a814b222a0522002c0051756000a005c0010296050c6f68140800b0024002800f000208240a1916302810016001800b0012003c00984770002076c0f382090282)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36953 : (runProg 6 (evenMask 217) (s36953,get4 s36953 0) p36953).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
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
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h7 h8 h16 h21 h36 h38 h44 h56 h71 h74 h80 h82 h85 h88 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have good : Claims4 f s36953 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3746,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u88 (R u82 Z1134 82) 88),(R Z4755 u8 8),(R u88 (R u82 Z1134 82) 88),(R u88 (R u82 Z1134 82) 88)⟩,⟨(R u121 Z2100 121),Z6528,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u56 Z2864 56),Z7723,(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z287,(R Z4016 u8 8),Z287,Z287⟩,⟨(R u91 Z1389 91),(R Z5063 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2341,Z6700,Z2341,Z2341⟩,⟨(R Z3099 u108 108),(R Z7810 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z639 u5 5),Z4264,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1538,Z5405,Z1538,Z1538⟩,⟨(R (R (R Z2483 u80 80) u104 104) u108 108),Z6878,(R (R (R Z2483 u80 80) u104 104) u108 108),(R (R (R Z2483 u80 80) u104 104) u108 108)⟩,Z3257⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4504,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1791,Z6016,Z1791,Z1791⟩,⟨Z2675,Z7347,Z2675,Z2675⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3811,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1228 88),(R Z4793 u8 8),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u74 Z2162 74),Z6558,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2932 121),(R Z7742 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4060,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u91 Z1424 91),Z5096,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2378,Z6769,Z2378,Z2378⟩,⟨(R u121 Z3149 121),Z7841,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z679,Z4322,Z679,Z679⟩,⟨(R u27 Z1560 27),Z5596,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2553,Z6982,Z2553,Z2553⟩,(R u56 Z3278 56)⟩,⟨⟨(R u82 (R Z935 u66 66) 82),(R Z4564 u36 36),(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6070 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2700,Z7365,Z2700,Z2700⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3862,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z4847 u8 8),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2222,Z6593,Z2222,Z2222⟩,⟨(R u57 Z2948 57),Z7764,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4126,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R Z1498 u85 85),(R Z5150 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2417,Z6837,Z2417,Z2417⟩,Z3187⟩,⟨⟨Z717,Z4372,Z717,Z717⟩,⟨Z1606,(R Z5769 u36 36),Z1606,Z1606⟩,⟨(R u82 Z2583 82),Z7000,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3306⟩,⟨⟨(R Z1014 u24 24),Z4624,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1897 101),Z6249,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u56 Z2768 56),Z7389,(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3614⟩⟩,⟨⟨⟨Z185,(R Z3976 u8 8),Z185,Z185⟩,⟨(R u82 Z1351 82),Z4905,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u37 Z2278 37),(R Z6626 u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2980 121),Z7787,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4166,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1515,Z5192,Z1515,Z1515⟩,⟨(R u44 (R u16 Z2442 16) 44),Z6855,(R u44 (R u16 Z2442 16) 44),(R u44 (R u16 Z2442 16) 44)⟩,Z3206⟩,⟨⟨(R u16 Z780 16),Z4444,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5968,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2641,Z7024,Z2641,Z2641⟩,Z3353⟩,⟨⟨Z1035,Z4686,Z1035,Z1035⟩,⟨(R u37 Z1960 37),Z6494,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u56 Z2811 56),Z7700,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1138 82),(R Z4760 u8 8),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨Z2117,Z6536,Z2117,Z2117⟩,⟨(R u56 Z2871 56),Z7727,(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z296 u66 66),(R Z4024 u8 8),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u27 Z1395 27),Z5072,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2351 u38 38),Z6715,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R Z3103 u108 108),(R Z7814 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z647,(R Z4276 u36 36),Z647,Z647⟩,⟨Z1542,(R Z5433 u36 36),Z1542,Z1542⟩,⟨(R u57 Z2490 57),Z6882,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3262⟩,⟨⟨(R u82 Z913 82),(R Z4516 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨Z1813,Z6023,Z1813,Z1813⟩,⟨Z2682,Z7351,Z2682,Z2682⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u88 Z1233 88),(R Z4806 u8 8),(R u88 Z1233 88),(R u88 Z1233 88)⟩,⟨(R u44 Z2172 44),Z6564,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2936 121),(R Z7746 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4084 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1429 91),(R Z5105 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2382,Z6774,Z2382,Z2382⟩,⟨Z3172,Z7849,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z686 16),(R Z4332 u36 36),(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1572 27),(R Z5667 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2563 u18 18),Z6987,(R Z2563 u18 18),(R Z2563 u18 18)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u91 Z964 91),(R Z4578 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1882 37),Z6080,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7369,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3566⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3874,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4857 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u44 Z2229 44),(R Z6606 u104 104),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u57 Z2952 57),Z7768,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,⟨Z1502,Z5162,Z1502,Z1502⟩,⟨Z2430,Z6842,Z2430,Z2430⟩,Z3194⟩,⟨⟨(R u16 Z728 16),Z4392,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u88 Z1634 88),(R Z5780 u36 36),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u82 Z2587 82),Z7005,(R u82 Z2587 82),(R u82 Z2587 82)⟩,(R Z3314 u120 120)⟩,⟨⟨(R u82 Z1019 82),Z4644,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u101 Z1902 101),Z6258,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2796,Z7395,Z2796,Z2796⟩,Z3620⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z3983 u8 8),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u27 Z1371 27),Z4925,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2291 37),Z6662,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7791,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4184,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1519,Z5297,Z1519,Z1519⟩,⟨(R u44 Z2446 44),(R Z6860 u104 104),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3210⟩,⟨⟨(R u16 Z787 16),Z4460,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5990,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2646,Z7028,Z2646,Z2646⟩,Z3373⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z4700,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1970 37),Z6510,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2819,Z7704,Z2819,Z2819⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3757,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1148,(R Z4769 u8 8),Z1148,Z1148⟩,⟨(R u44 Z2129 44),(R Z6540 u104 104),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R u56 (R Z2884 u24 24) 56),Z7731,(R u56 (R Z2884 u24 24) 56),(R u56 (R Z2884 u24 24) 56)⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),(R Z4032 u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8),(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨(R u27 Z1399 27),Z5083,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2366,(R Z6723 u104 104),Z2366,Z2366⟩,⟨(R u57 Z3118 57),Z7833,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z666,Z4290,Z666,Z666⟩,⟨Z1547,Z5452,Z1547,Z1547⟩,⟨(R u121 Z2525 121),Z6923,(R u121 Z2525 121),(R u121 Z2525 121)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u82 Z920 82),Z4530,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1847,Z6060,Z1847,Z1847⟩,⟨Z2689,Z7356,Z2689,Z2689⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1241 88),(R Z4827 u8 8),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z2207,(R Z6572 u104 104),Z2207,Z2207⟩,⟨(R u121 Z2940 121),Z7756,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z489 74),Z4098,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u21 Z1455 21),Z5125,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2389,Z6778,Z2389,Z2389⟩,Z3176⟩,⟨⟨(R u74 Z703 74),Z4346,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1586 91),Z5736,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2571 82),Z6991,(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3291⟩,⟨⟨(R u91 Z977 91),Z4592,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1889 101),Z6089,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u101 Z2738 101),(R Z7374 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3880,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1307,(R (R Z4865 u8 8) u36 36),Z1307,Z1307⟩,⟨(R u44 Z2236 44),(R Z6616 u104 104),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R u57 Z2956 57),(R Z7773 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4150 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1506,Z5175,Z1506,Z1506⟩,⟨Z2434,Z6846,Z2434,Z2434⟩,Z3198⟩,⟨⟨(R u7 Z739 7),Z4412,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨(R u88 Z1650 88),Z5820,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2616,(R Z7010 u104 104),Z2616,Z2616⟩,Z3319⟩,⟨⟨(R u88 (R u82 Z1027 82) 88),Z4656,(R u88 (R u82 Z1027 82) 88),(R u88 (R u82 Z1027 82) 88)⟩,⟨(R u101 Z1937 101),Z6272,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R Z2801 u120 120),Z7691,(R Z2801 u120 120),(R Z2801 u120 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3992 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u91 Z1380 91),(R Z5018 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2311 101),Z6676,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7795,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4206,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1526,Z5350,Z1526,Z1526⟩,⟨(R u16 Z2450 16),Z6870,(R u16 Z2450 16),(R u16 Z2450 16)⟩,Z3233⟩,⟨⟨(R u16 Z796 16),(R Z4476 u36 36),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R Z1760 u66 66),Z5995,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨Z2651,Z7032,Z2651,Z2651⟩,Z3380⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),Z4728,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z6517,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨(R Z2854 u120 120),(R Z7709 u104 104),(R Z2854 u120 120),(R Z2854 u120 120)⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1167 7),(R (R Z4774 u8 8) u36 36),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u74 Z2150 74),Z6552,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2925 57),Z7737,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4046 u8 8),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u27 Z1403 27),Z5090,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2372,Z6728,Z2372,Z2372⟩,⟨(R u121 Z3138 121),Z7837,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z671,Z4308,Z671,Z671⟩,⟨Z1552,(R Z5471 u36 36),Z1552,Z1552⟩,⟨Z2542,Z6928,Z2542,Z2542⟩,(R u56 Z3273 56)⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4548,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6066,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2696 u120 120),Z7360,(R Z2696 u120 120),(R Z2696 u120 120)⟩,Z3510⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3858,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R u88 Z1250 88) u120 120),(R Z4838 u8 8),(R (R u88 Z1250 88) u120 120),(R (R u88 Z1250 88) u120 120)⟩,⟨(R Z2217 u108 108),Z6584,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2944 121),Z7760,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u74 Z498 74),Z4116,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1483,Z5135,Z1483,Z1483⟩,⟨Z2404,Z6833,Z2404,Z2404⟩,Z3181⟩,⟨⟨Z707,Z4360,Z707,Z707⟩,⟨(R u91 Z1596 91),(R Z5754 u36 36),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2579,Z6996,Z2579,Z2579⟩,Z3297⟩,⟨⟨Z985,Z4604,Z985,Z985⟩,⟨(R u101 Z1893 101),Z6093,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2755 56),Z7384,(R u56 Z2755 56),(R u56 Z2755 56)⟩,Z3598⟩⟩,⟨⟨⟨Z174,Z3884,Z174,Z174⟩,⟨(R u74 Z1345 74),(R Z4887 u8 8),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2246 44),(R Z6620 u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2976 121),Z7783,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4158,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1511,Z5180,Z1511,Z1511⟩,⟨Z2438,Z6851,Z2438,Z2438⟩,Z3202⟩,⟨⟨(R (R Z772 u71 71) u80 80),Z4424,(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5854,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2627,(R Z7014 u104 104),Z2627,Z2627⟩,Z3339⟩,⟨⟨(R u82 Z1031 82),Z4674,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1941 101),Z6282,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2805 u120 120),Z7695,(R Z2805 u120 120),(R Z2805 u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z4006 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1384 91),Z5026,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2320 101),Z6689,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u44 Z3069 44),(R Z7806 u104 104),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z621,Z4232,Z621,Z621⟩,⟨Z1531,(R Z5376 u36 36),Z1531,Z1531⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6874,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩,Z3240⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4490,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1765,(R Z5999 u104 104),Z1765,Z1765⟩,⟨(R u56 Z2658 56),Z7036,(R u56 Z2658 56),(R u56 Z2658 56)⟩,Z3386⟩,⟨⟨(R u21 Z1105 21),(R Z4744 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6522,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2858,Z7719,Z2858,Z2858⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3747,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1135 88),(R Z4756 u8 8),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨(R u121 Z2102 121),Z6530,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u56 Z2865 56),Z7724,(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨Z289,(R Z4020 u8 8),Z289,Z289⟩,⟨(R u91 Z1390 91),Z5065,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,Z6701,Z2345,Z2345⟩,⟨Z3100,(R Z7811 u104 104),Z3100,Z3100⟩⟩,⟨⟨(R Z640 u5 5),Z4268,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1539,Z5409,Z1539,Z1539⟩,⟨(R (R Z2485 u80 80) u104 104),Z6879,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,Z3258⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4508,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1799,Z6018,Z1799,Z1799⟩,⟨Z2676,Z7348,Z2676,Z2676⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 Z1229 88),(R Z4794 u8 8),(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨(R u74 Z2163 74),Z6560,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2933 121),(R Z7743 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z4064,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u91 Z1426 91),Z5097,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2379,Z6770,Z2379,Z2379⟩,⟨(R u121 Z3150 121),Z7843,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z680,Z4324,Z680,Z680⟩,⟨(R u27 Z1564 27),Z5606,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2555,Z6983,Z2555,Z2555⟩,(R u56 Z3279 56)⟩,⟨⟨(R u27 Z941 27),(R Z4568 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6071 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u37 Z2703 37),Z7366,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3864,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4849 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2224 44),Z6596,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 Z2949 57),Z7765,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4128,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R Z1499 u85 85),(R Z5152 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2418,Z6838,Z2418,Z2418⟩,Z3188⟩,⟨⟨(R Z721 u80 80),(R Z4382 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u16 Z1618 16),(R Z5771 u36 36),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2584,(R Z7001 u104 104),Z2584,Z2584⟩,Z3309⟩,⟨⟨(R (R Z1015 u18 18) u24 24),Z4628,(R (R Z1015 u18 18) u24 24),(R (R Z1015 u18 18) u24 24)⟩,⟨(R u101 Z1898 101),Z6250,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2771,Z7390,Z2771,Z2771⟩,Z3615⟩⟩,⟨⟨⟨Z186,(R Z3978 u8 8),Z186,Z186⟩,⟨(R u82 (R u74 Z1353 74) 82),Z4910,(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨(R u37 Z2281 37),(R Z6628 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2981 121),Z7788,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z560,Z4178,Z560,Z560⟩,⟨Z1516,Z5210,Z1516,Z1516⟩,⟨Z2443,(R Z6857 u104 104),Z2443,Z2443⟩,Z3207⟩,⟨⟨(R u16 Z781 16),Z4446,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨Z2642,Z7025,Z2642,Z2642⟩,Z3355⟩,⟨⟨(R u21 Z1044 21),Z4688,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1961 37),Z6496,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u56 Z2813 56),Z7701,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3753,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1139 82),(R Z4761 u8 8),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u44 Z2118 44),(R Z6537 u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨(R u56 Z2873 56),Z7728,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R Z298 u66 66),(R Z4026 u8 8),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u27 Z1396 27),Z5073,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2353 u38 38),Z6720,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3105,(R Z7815 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z656,Z4280,Z656,Z656⟩,⟨Z1544,Z5441,Z1544,Z1544⟩,⟨(R u121 Z2516 121),Z6883,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3263⟩,⟨⟨(R u82 Z914 82),Z4520,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1814,Z6038,Z1814,Z1814⟩,⟨Z2683,Z7352,Z2683,Z2683⟩,Z3469⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3829,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u88 Z1235 88),(R Z4810 u8 8),(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨(R u44 Z2175 44),Z6566,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2937 121),(R Z7747 u104 104),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1430 91),Z5108,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2383,Z6775,Z2383,Z2383⟩,⟨Z3173,Z7850,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z687 16),Z4334,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u91 Z1580 91),Z5690,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2564 u18 18),Z6988,(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3283⟩,⟨⟨(R u91 Z970 91),(R Z4580 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1883 37),Z6082,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u101 Z2729 101),(R Z7371 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3568⟩⟩,⟨⟨⟨Z141,Z3875,Z141,Z141⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4861 u8 8) u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u44 Z2230 44),(R Z6608 u104 104),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u57 Z2953 57),(R Z7770 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u27 Z515 27),Z4142,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1503,Z5165,Z1503,Z1503⟩,⟨Z2431,Z6843,Z2431,Z2431⟩,Z3195⟩,⟨⟨(R u16 (R u7 Z729 7) 16),Z4398,(R u16 (R u7 Z729 7) 16),(R u16 (R u7 Z729 7) 16)⟩,⟨(R u88 Z1641 88),Z5789,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨Z2588,Z7006,Z2588,Z2588⟩,(R Z3315 u120 120)⟩,⟨⟨(R u88 Z1021 88),Z4648,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1903 101),(R Z6262 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2797,Z7396,Z2797,Z2797⟩,Z3632⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3984 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u27 Z1377 27),Z5005,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2304 101),Z6664,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7792,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u16 Z582 16),Z4188,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1520,(R Z5317 u36 36),Z1520,Z1520⟩,⟨(R u44 Z2447 44),(R Z6861 u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3211⟩,⟨⟨(R u16 Z789 16),Z4464,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R Z1737 u38 38),Z5991,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2647,Z7029,Z2647,Z2647⟩,Z3375⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z4704,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 (R u7 Z1971 7) 37),Z6512,(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2824,(R Z7706 u104 104),Z2824,Z2824⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u21 (R u7 Z1160 7) 21),(R Z4770 u8 8),(R u21 (R u7 Z1160 7) 21),(R u21 (R u7 Z1160 7) 21)⟩,⟨(R u44 Z2131 44),Z6546,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z2915 57),Z7732,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),(R Z4038 u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8),(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨(R u27 Z1400 27),Z5085,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,Z6725,Z2367,Z2367⟩,⟨(R u121 Z3132 121),Z7834,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z668,Z4292,Z668,Z668⟩,⟨Z1548,(R Z5454 u36 36),Z1548,Z1548⟩,⟨(R u121 Z2529 121),(R Z6924 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u82 Z922 82),Z4532,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1848,Z6062,Z1848,Z1848⟩,⟨Z2693,Z7357,Z2693,Z2693⟩,Z3475⟩⟩,⟨⟨⟨Z88,Z3837,Z88,Z88⟩,⟨(R u88 Z1244 88),(R (R Z4828 u8 8) u36 36),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨Z2209,Z6578,Z2209,Z2209⟩,⟨(R u121 Z2941 121),Z7757,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z491 74),Z4100,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨Z1470,Z5127,Z1470,Z1470⟩,⟨Z2392,Z6829,Z2392,Z2392⟩,Z3178⟩,⟨⟨(R u74 Z704 74),Z4348,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u91 Z1590 91),Z5737,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2573,Z6992,Z2573,Z2573⟩,Z3293⟩,⟨⟨(R u91 Z979 91),Z4596,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1890 101),Z6090,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u101 Z2740 101),(R Z7375 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3881,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1330 u10 10),(R (R Z4866 u8 8) u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2239 44),(R Z6617 u104 104),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2973 121),(R Z7774 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4152 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1507,Z5176,Z1507,Z1507⟩,⟨Z2435,Z6847,Z2435,Z2435⟩,Z3199⟩,⟨⟨Z763,Z4416,Z763,Z763⟩,⟨(R Z1655 u80 80),Z5850,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2621,(R Z7011 u104 104),Z2621,Z2621⟩,Z3321⟩,⟨⟨(R u88 (R u82 Z1028 82) 88),Z4664,(R u88 (R u82 Z1028 82) 88),(R u88 (R u82 Z1028 82) 88)⟩,⟨(R u101 Z1938 101),Z6274,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2802 u120 120),Z7692,(R Z2802 u120 120),(R Z2802 u120 120)⟩,Z3639⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3996 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1381 91),(R Z5019 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2313 101),Z6678,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7803 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4208,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1528,(R Z5363 u36 36),Z1528,Z1528⟩,⟨(R u16 Z2451 16),Z6871,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3234⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4478,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R Z1761 u66 66),Z5996,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u56 Z2652 56),Z7033,(R u56 Z2652 56),(R u56 Z2652 56)⟩,Z3382⟩,⟨⟨Z1095,Z4732,Z1095,Z1095⟩,⟨(R u101 Z1995 101),Z6519,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2855 u120 120),(R Z7710 u104 104),(R Z2855 u120 120),(R Z2855 u120 120)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1181 88),(R Z4777 u8 8),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u74 Z2152 74),Z6554,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u57 Z2929 57),Z7738,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R (R Z401 u71 71) u80 80) u104 104),(R Z4048 u8 8),(R (R (R Z401 u71 71) u80 80) u104 104),(R (R (R Z401 u71 71) u80 80) u104 104)⟩,⟨(R u27 Z1404 27),Z5091,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2374,Z6729,Z2374,Z2374⟩,⟨(R u121 Z3142 121),Z7838,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u16 Z673 16),Z4312,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R u27 Z1554 27),Z5491,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2544,Z6929,Z2544,Z2544⟩,Z3274⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4552,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6067,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2697,Z7361,Z2697,Z2697⟩,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u88 Z1251 88) u120 120),(R (R Z4839 u8 8) u36 36),(R (R u88 Z1251 88) u120 120),(R (R u88 Z1251 88) u120 120)⟩,⟨(R Z2219 u108 108),Z6588,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 Z2945 121),Z7761,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z501 74),Z4120,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R Z1494 u85 85),Z5136,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2406,Z6834,Z2406,Z2406⟩,Z3182⟩,⟨⟨(R u74 Z714 74),Z4364,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1597 91),(R Z5756 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u82 Z2580 82),Z6997,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3300⟩,⟨⟨Z989,Z4612,Z989,Z989⟩,⟨(R u101 Z1894 101),Z6096,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2758,Z7385,Z2758,Z2758⟩,Z3599⟩⟩,⟨⟨⟨Z175,Z3886,Z175,Z175⟩,⟨(R u82 (R u74 Z1347 74) 82),(R Z4888 u8 8),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6621 u104 104),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨(R u121 Z2977 121),Z7784,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4160,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1512,Z5184,Z1512,Z1512⟩,⟨(R u16 Z2439 16),Z6852,(R u16 Z2439 16),(R u16 Z2439 16)⟩,Z3203⟩,⟨⟨(R (R Z774 u71 71) u80 80),Z4428,(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5954,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2630,(R Z7015 u104 104),Z2630,Z2630⟩,Z3341⟩,⟨⟨(R u88 Z1032 88),Z4676,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R Z1957 u104 104),Z6284,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2806,Z7696,Z2806,Z2806⟩,Z3645⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z4008 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1385 91),Z5029,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2322 101),Z6691,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3074,(R Z7807 u104 104),Z3074,Z3074⟩⟩,⟨⟨Z622,Z4250,Z622,Z622⟩,⟨Z1533,(R Z5377 u36 36),Z1533,Z1533⟩,⟨(R u16 Z2455 16),Z6875,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3245⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4492,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R Z1786 u36 36),(R Z6000 u104 104),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u56 Z2660 56),Z7343,(R u56 Z2660 56),(R u56 Z2660 56)⟩,Z3388⟩,⟨⟨Z1115,(R Z4748 u8 8),Z1115,Z1115⟩,⟨(R u57 Z2067 57),Z6523,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u56 Z2860 56),Z7720,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3742⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u88 Z1136 88),(R (R Z4758 u8 8) u36 36),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R u121 Z2109 121),Z6532,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2867 56),Z7725,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨(R Z294 u66 66),(R Z4022 u8 8),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u91 Z1392 91),Z5066,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2348,Z6709,Z2348,Z2348⟩,⟨(R Z3101 u108 108),(R Z7812 u104 104),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R Z642 u5 5),Z4272,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1540,Z5431,Z1540,Z1540⟩,⟨(R (R (R Z2486 u80 80) u104 104) u108 108),Z6880,(R (R (R Z2486 u80 80) u104 104) u108 108),(R (R (R Z2486 u80 80) u104 104) u108 108)⟩,Z3259⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4510,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1801,Z6020,Z1801,Z1801⟩,⟨Z2677,Z7349,Z2677,Z2677⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3823,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u88 Z1230 88),(R Z4796 u8 8),(R u88 Z1230 88),(R u88 Z1230 88)⟩,⟨(R Z2164 u108 108),Z6561,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2934 121),(R Z7744 u104 104),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4072,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u91 Z1427 91),Z5099,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2380,(R Z6771 u104 104),Z2380,Z2380⟩,⟨Z3155,Z7844,Z3155,Z3155⟩⟩,⟨⟨Z681,Z4328,Z681,Z681⟩,⟨(R u27 Z1570 27),(R Z5612 u36 36),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2558,(R Z6984 u104 104),Z2558,Z2558⟩,Z3280⟩,⟨⟨(R u27 Z945 27),(R Z4570 u36 36),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1879 37),(R Z6072 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u37 Z2708 37),Z7367,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4852 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2226 44),Z6598,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2950 57),Z7766,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4130,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1500,(R Z5154 u36 36),Z1500,Z1500⟩,⟨Z2427,Z6839,Z2427,Z2427⟩,Z3192⟩,⟨⟨Z724,(R Z4384 u36 36),Z724,Z724⟩,⟨(R u16 Z1622 16),(R Z5774 u36 36),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u82 Z2585 82),Z7003,(R u82 Z2585 82),(R u82 Z2585 82)⟩,(R Z3311 u120 120)⟩,⟨⟨(R u88 (R u82 Z1016 82) 88),Z4632,(R u88 (R u82 Z1016 82) 88),(R u88 (R u82 Z1016 82) 88)⟩,⟨(R u101 Z1899 101),Z6254,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2778 u38 38),Z7392,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3616⟩⟩,⟨⟨⟨Z187,(R Z3980 u8 8),Z187,Z187⟩,⟨(R u27 Z1364 27),(R Z4911 u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2284 37),Z6654,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2982 121),Z7789,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z565,Z4180,Z565,Z565⟩,⟨Z1517,(R Z5248 u36 36),Z1517,Z1517⟩,⟨(R u16 Z2444 16),(R Z6858 u104 104),(R u16 Z2444 16),(R u16 Z2444 16)⟩,Z3208⟩,⟨⟨(R u16 Z783 16),Z4448,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5988,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2644,Z7026,Z2644,Z2644⟩,Z3359⟩,⟨⟨(R u21 Z1046 21),Z4690,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u37 (R u7 Z1962 7) 37),(R Z6502 u104 104),(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨(R u56 Z2814 56),Z7702,(R u56 Z2814 56),(R u56 Z2814 56)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3754,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1140 82),(R Z4765 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2119 44),(R Z6538 u104 104),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u56 Z2876 56),Z7729,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4028 u8 8),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u27 Z1397 27),(R Z5078 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2354 u38 38),Z6721,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3106 57),(R Z7816 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z660,Z4284,Z660,Z660⟩,⟨Z1545,Z5443,Z1545,Z1545⟩,⟨(R u121 Z2519 121),Z6921,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3264⟩,⟨⟨(R u82 Z916 82),Z4524,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨Z1815,Z6040,Z1815,Z1815⟩,⟨Z2687,Z7353,Z2687,Z2687⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 Z1238 88),(R Z4823 u8 8),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨(R u44 Z2179 44),Z6568,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u121 Z2938 121),Z7754,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z486 74),Z4092,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1446,Z5115,Z1446,Z1446⟩,⟨Z2386,Z6776,Z2386,Z2386⟩,⟨Z3174,Z7852,Z3174,Z3174⟩⟩,⟨⟨Z691,Z4336,Z691,Z691⟩,⟨(R u91 Z1584 91),(R Z5710 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2567 u18 18),Z6989,(R Z2567 u18 18),(R Z2567 u18 18)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u91 Z971 91),(R Z4584 u36 36),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1885 37),Z6084,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u101 Z2732 101),(R Z7372 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3570⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3876,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4862 u8 8) u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u44 Z2233 44),(R Z6612 u104 104),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u57 Z2954 57),(R Z7771 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4146,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1504,Z5169,Z1504,Z1504⟩,⟨Z2432,Z6844,Z2432,Z2432⟩,Z3196⟩,⟨⟨(R u16 (R u7 Z732 7) 16),Z4404,(R u16 (R u7 Z732 7) 16),(R u16 (R u7 Z732 7) 16)⟩,⟨(R u88 Z1643 88),Z5793,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨Z2594,Z7007,Z2594,Z2594⟩,(R Z3316 u120 120)⟩,⟨⟨(R u88 Z1022 88),Z4650,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1904 101),(R Z6264 u104 104),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2798,Z7688,Z2798,Z2798⟩,Z3633⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3988 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1378 91),(R Z5013 u36 36),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2307 101),Z6665,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7793,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u44 (R u16 Z583 16) 44),Z4192,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨Z1524,Z5320,Z1524,Z1524⟩,⟨(R u44 (R u16 Z2448 16) 44),(R Z6862 u104 104),(R u44 (R u16 Z2448 16) 44),(R u44 (R u16 Z2448 16) 44)⟩,Z3219⟩,⟨⟨(R u16 Z790 16),Z4468,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1750,Z5992,Z1750,Z1750⟩,⟨(R u56 Z2648 56),Z7030,(R u56 Z2648 56),(R u56 Z2648 56)⟩,Z3376⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z4708,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1972 37),Z6514,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2850,(R Z7707 u104 104),Z2850,Z2850⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3778,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u21 (R u7 Z1162 7) 21),(R Z4771 u8 8),(R u21 (R u7 Z1162 7) 21),(R u21 (R u7 Z1162 7) 21)⟩,⟨Z2134,Z6548,Z2134,Z2134⟩,⟨(R u57 Z2916 57),(R Z7733 u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),(R Z4040 u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8),(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨(R u27 Z1401 27),Z5086,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,Z6726,Z2368,Z2368⟩,⟨(R u121 Z3136 121),Z7835,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z669,Z4296,Z669,Z669⟩,⟨Z1550,Z5462,Z1550,Z1550⟩,⟨Z2537,Z6926,Z2537,Z2537⟩,Z3271⟩,⟨⟨(R u82 Z924 82),Z4536,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1854,Z6064,Z1854,Z1854⟩,⟨(R Z2694 u120 120),Z7358,(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3508⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u88 Z1248 88),(R Z4831 u8 8),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z2211,Z6580,Z2211,Z2211⟩,⟨(R u121 Z2942 121),Z7758,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z495 74),Z4104,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1476,(R Z5128 u36 36),Z1476,Z1476⟩,⟨Z2395,Z6830,Z2395,Z2395⟩,Z3179⟩,⟨⟨Z705,Z4352,Z705,Z705⟩,⟨(R u91 Z1591 91),Z5742,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u82 Z2574 82),(R Z6993 u104 104),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3294⟩,⟨⟨(R u91 Z980 91),Z4598,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1891 101),Z6091,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2748 u85 85),(R Z7376 u104 104),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3579⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3882,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4869 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2242 44),(R Z6618 u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z2974 121),(R Z7775 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4154,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1508,Z5177,Z1508,Z1508⟩,⟨(R u44 Z2436 44),(R Z6848 u104 104),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3200⟩,⟨⟨Z766,Z4418,Z766,Z766⟩,⟨Z1659,Z5851,Z1659,Z1659⟩,⟨Z2623,(R Z7012 u104 104),Z2623,Z2623⟩,Z3322⟩,⟨⟨(R u82 Z1029 82),Z4668,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1939 101),Z6278,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2803 u120 120),Z7693,(R Z2803 u120 120),(R Z2803 u120 120)⟩,Z3641⟩⟩,⟨⟨⟨Z247,(R Z4000 u8 8),Z247,Z247⟩,⟨(R u91 Z1382 91),Z5021,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2316 101),Z6680,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7804 u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4226,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1529,Z5372,Z1529,Z1529⟩,⟨(R u44 Z2452 44),Z6872,(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3236⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4484,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R Z1762 u66 66),(R Z5997 u104 104),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨(R u56 Z2654 56),Z7034,(R u56 Z2654 56),(R u56 Z2654 56)⟩,Z3384⟩,⟨⟨(R u21 Z1103 21),(R Z4734 u8 8),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u101 Z1996 101),Z6520,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2856 u120 120),(R Z7711 u104 104),(R Z2856 u120 120),(R Z2856 u120 120)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3787,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1183 88),(R Z4782 u8 8),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2160,Z6556,Z2160,Z2160⟩,⟨(R u121 Z2930 121),Z7739,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z406,Z4050,Z406,Z406⟩,⟨(R u91 Z1421 91),(R Z5092 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2376,Z6730,Z2376,Z2376⟩,⟨(R u121 Z3143 121),Z7839,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4316,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u27 Z1558 27),Z5571,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2547,Z6930,Z2547,Z2547⟩,(R u56 Z3275 56)⟩,⟨⟨(R u82 (R Z933 u66 66) 82),(R Z4556 u36 36),(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R Z1867 u104 104),Z6068,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2698 u120 120),(R Z7362 u104 104),(R Z2698 u120 120),(R Z2698 u120 120)⟩,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3860,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R u88 Z1252 88) u120 120),(R Z4842 u8 8),(R (R u88 Z1252 88) u120 120),(R (R u88 Z1252 88) u120 120)⟩,⟨(R Z2220 u108 108),Z6590,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z2946,Z7762,Z2946,Z2946⟩⟩,⟨⟨(R u74 Z504 74),Z4122,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R Z1495 u85 85),Z5141,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2414,Z6835,Z2414,Z2414⟩,Z3184⟩,⟨⟨(R u74 Z715 74),Z4366,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u91 Z1598 91),(R Z5761 u36 36),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2581,Z6998,Z2581,Z2581⟩,Z3302⟩,⟨⟨(R (R Z1011 u18 18) u24 24),Z4616,(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,⟨(R u101 Z1895 101),Z6098,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u56 Z2764 56),Z7386,(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3603⟩⟩,⟨⟨⟨Z176,Z3887,Z176,Z176⟩,⟨(R u82 Z1348 82),(R Z4895 u8 8),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6622 u104 104),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2978 121),Z7785,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4162,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1513,Z5190,Z1513,Z1513⟩,⟨(R u44 Z2440 44),Z6853,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3204⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R Z4432 u36 36),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5956,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2632,Z7022,Z2632,Z2632⟩,Z3351⟩,⟨⟨(R u88 Z1033 88),Z4682,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z1958,Z6285,Z1958,Z1958⟩,⟨(R u56 Z2808 56),(R Z7697 u104 104),(R u56 Z2808 56),(R u56 Z2808 56)⟩,Z3651⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R Z4010 u8 8) u36 36),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u91 Z1387 91),Z5033,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2329,Z6693,Z2329,Z2329⟩,⟨Z3089,(R Z7808 u104 104),Z3089,Z3089⟩⟩,⟨⟨Z628,Z4256,Z628,Z628⟩,⟨Z1535,(R Z5379 u36 36),Z1535,Z1535⟩,⟨Z2464,Z6876,Z2464,Z2464⟩,Z3246⟩,⟨⟨Z830,Z4496,Z830,Z830⟩,⟨(R Z1787 u36 36),Z6006,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2662,Z7344,Z2662,Z2662⟩,Z3390⟩,⟨⟨(R u88 (R u82 Z1132 82) 88),(R Z4751 u8 8),(R u88 (R u82 Z1132 82) 88),(R u88 (R u82 Z1132 82) 88)⟩,⟨(R u121 Z2093 121),Z6524,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u56 Z2861 56),Z7721,(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u88 Z1137 88),(R Z4759 u8 8),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z2112,Z6534,Z2112,Z2112⟩,⟨(R u56 Z2870 56),Z7726,(R u56 Z2870 56),(R u56 Z2870 56)⟩⟩,⟨⟨(R Z295 u66 66),(R Z4023 u8 8),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u91 Z1393 91),Z5071,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z6712,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3102 u108 108),(R Z7813 u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R Z643 u5 5),(R Z4274 u36 36),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1541,Z5432,Z1541,Z1541⟩,⟨(R (R (R Z2487 u80 80) u104 104) u108 108),Z6881,(R (R (R Z2487 u80 80) u104 104) u108 108),(R (R (R Z2487 u80 80) u104 104) u108 108)⟩,Z3260⟩,⟨⟨(R u82 Z911 82),Z4512,(R u82 Z911 82),(R u82 Z911 82)⟩,⟨Z1812,Z6021,Z1812,Z1812⟩,⟨Z2681,Z7350,Z2681,Z2681⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3826,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 Z1232 88),(R (R Z4803 u8 8) u36 36),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2170,Z6562,Z2170,Z2170⟩,⟨(R u121 Z2935 121),(R Z7745 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4080,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1428 91),Z5100,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2381,Z6773,Z2381,Z2381⟩,⟨Z3158,Z7846,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z685 16),(R Z4330 u36 36),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1571 27),Z5661,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2562,Z6986,Z2562,Z2562⟩,(R u56 Z3281 56)⟩,⟨⟨(R u27 Z954 27),(R Z4572 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),Z6078,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7368,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4856 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2227 44),Z6600,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u57 Z2951 57),Z7767,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4139,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1501,(R Z5155 u36 36),Z1501,Z1501⟩,⟨Z2429,(R Z6840 u104 104),Z2429,Z2429⟩,Z3193⟩,⟨⟨(R u16 (R u7 Z726 7) 16),Z4388,(R u16 (R u7 Z726 7) 16),(R u16 (R u7 Z726 7) 16)⟩,⟨(R Z1628 u24 24),(R Z5776 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u82 Z2586 82),Z7004,(R u82 Z2586 82),(R u82 Z2586 82)⟩,(R Z3312 u120 120)⟩,⟨⟨(R u82 Z1018 82),Z4640,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1901 101),Z6256,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2784,Z7393,Z2784,Z2784⟩,Z3619⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z3982 u8 8),(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u27 Z1368 27),Z4914,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2285 37),Z6660,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7790,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4182,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨Z1518,(R Z5270 u36 36),Z1518,Z1518⟩,⟨(R u16 Z2445 16),(R Z6859 u104 104),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3209⟩,⟨⟨(R u16 Z784 16),Z4452,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5989,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2645,Z7027,Z2645,Z2645⟩,Z3372⟩,⟨⟨(R u21 Z1051 21),Z4692,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1969 37),(R Z6504 u104 104),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u56 Z2815 56),Z7703,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3756,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1141,(R Z4766 u8 8),Z1141,Z1141⟩,⟨(R u44 Z2128 44),(R Z6539 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u56 (R Z2881 u24 24) 56),Z7730,(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),(R Z4030 u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8),(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨(R u27 Z1398 27),Z5082,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2355 u38 38),Z6722,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z3112 57),(R Z7817 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z665,Z4288,Z665,Z665⟩,⟨Z1546,(R Z5444 u36 36),Z1546,Z1546⟩,⟨(R u121 Z2523 121),Z6922,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3265⟩,⟨⟨(R u82 Z918 82),Z4528,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1817,Z6058,Z1817,Z1817⟩,⟨Z2688,(R Z7354 u104 104),Z2688,Z2688⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 Z1239 88),(R Z4826 u8 8),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z2196,(R Z6570 u104 104),Z2196,Z2196⟩,⟨(R u121 Z2939 121),Z7755,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z488 74),Z4096,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1447,Z5116,Z1447,Z1447⟩,⟨Z2388,Z6777,Z2388,Z2388⟩,Z3175⟩,⟨⟨(R u74 Z702 74),Z4344,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1585 91),Z5735,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2570,Z6990,Z2570,Z2570⟩,Z3287⟩,⟨⟨(R u91 Z973 91),(R Z4588 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6088,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u101 Z2734 101),(R Z7373 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3879,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4863 u8 8) u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2235 44),(R Z6614 u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R u57 Z2955 57),(R Z7772 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4148,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1505,Z5171,Z1505,Z1505⟩,⟨Z2433,Z6845,Z2433,Z2433⟩,Z3197⟩,⟨⟨(R u16 (R u7 Z733 7) 16),Z4410,(R u16 (R u7 Z733 7) 16),(R u16 (R u7 Z733 7) 16)⟩,⟨(R u88 Z1647 88),Z5799,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2600,Z7008,Z2600,Z2600⟩,Z3317⟩,⟨⟨(R u88 (R u82 Z1026 82) 88),Z4652,(R u88 (R u82 Z1026 82) 88),(R u88 (R u82 Z1026 82) 88)⟩,⟨(R u101 Z1936 101),Z6270,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2800 u120 120),(R Z7689 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3635⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3990 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1379 91),(R Z5014 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2310 101),Z6668,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7794,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u44 (R u16 Z584 16) 44),Z4204,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨Z1525,(R Z5342 u36 36),Z1525,Z1525⟩,⟨Z2449,Z6869,Z2449,Z2449⟩,Z3232⟩,⟨⟨(R u16 Z793 16),Z4472,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1752,Z5993,Z1752,Z1752⟩,⟨Z2649,Z7031,Z2649,Z2649⟩,Z3378⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z4724,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z6516,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨(R Z2853 u120 120),(R Z7708 u104 104),(R Z2853 u120 120),(R Z2853 u120 120)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u21 (R u7 Z1164 7) 21),(R Z4772 u8 8),(R u21 (R u7 Z1164 7) 21),(R u21 (R u7 Z1164 7) 21)⟩,⟨Z2148,Z6550,Z2148,Z2148⟩,⟨(R u57 Z2923 57),Z7735,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),(R Z4044 u8 8),(R u7 (R Z326 u5 5) 7),(R u7 (R Z326 u5 5) 7)⟩,⟨(R u27 Z1402 27),Z5089,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,Z6727,Z2371,Z2371⟩,⟨(R u121 Z3137 121),Z7836,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z670,Z4304,Z670,Z670⟩,⟨Z1551,(R Z5468 u36 36),Z1551,Z1551⟩,⟨Z2541,Z6927,Z2541,Z2541⟩,(R u56 Z3272 56)⟩,⟨⟨(R u82 Z927 82),Z4544,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1860,Z6065,Z1860,Z1860⟩,⟨(R Z2695 u120 120),Z7359,(R Z2695 u120 120),(R Z2695 u120 120)⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R u88 Z1249 88) u120 120),(R Z4836 u8 8),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨Z2214,Z6582,Z2214,Z2214⟩,⟨(R u121 Z2943 121),Z7759,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z497 74),Z4112,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨Z1477,Z5131,Z1477,Z1477⟩,⟨Z2401,(R Z6831 u104 104),Z2401,Z2401⟩,Z3180⟩,⟨⟨Z706,Z4358,Z706,Z706⟩,⟨(R u91 Z1592 91),Z5751,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2577 82),Z6995,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3296⟩,⟨⟨(R u91 Z982 91),Z4600,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1892 101),Z6092,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2753,Z7383,Z2753,Z2753⟩,Z3593⟩⟩,⟨⟨⟨Z172,Z3883,Z172,Z172⟩,⟨(R u82 Z1344 82),(R Z4886 u8 8),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6619 u104 104),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u121 Z2975 121),Z7782,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4156,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1509,Z5178,Z1509,Z1509⟩,⟨Z2437,Z6850,Z2437,Z2437⟩,Z3201⟩,⟨⟨(R (R Z771 u71 71) u80 80),Z4420,(R (R Z771 u71 71) u80 80),(R (R Z771 u71 71) u80 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5852,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2626,(R Z7013 u104 104),Z2626,Z2626⟩,Z3326⟩,⟨⟨(R u82 Z1030 82),Z4672,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1940 101),Z6280,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,Z7694,Z2804,Z2804⟩,Z3642⟩⟩,⟨⟨⟨Z264,(R Z4004 u8 8),Z264,Z264⟩,⟨(R u91 Z1383 91),Z5022,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2317 101),Z6684,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3052,(R Z7805 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z618,Z4228,Z618,Z618⟩,⟨Z1530,(R Z5375 u36 36),Z1530,Z1530⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6873,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩,Z3239⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4488,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1763 u66 66),(R Z5998 u104 104),(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2656,Z7035,Z2656,Z2656⟩,Z3385⟩,⟨⟨(R u21 Z1104 21),(R (R Z4741 u8 8) u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1998 101),Z6521,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R Z2857 u120 120),Z7718,(R Z2857 u120 120),(R Z2857 u120 120)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3792,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1200 u71 71) u85 85),(R (R Z4789 u8 8) u36 36),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u74 Z2161 74),Z6557,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2931 121),Z7740,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z429 u10 10),Z4052,(R Z429 u10 10),(R Z429 u10 10)⟩,⟨(R u91 Z1423 91),Z5095,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2377,Z6768,Z2377,Z2377⟩,⟨(R u121 Z3144 121),Z7840,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4320,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u27 Z1559 27),Z5587,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2552,Z6931,Z2552,Z2552⟩,Z3277⟩,⟨⟨(R u82 (R Z934 u66 66) 82),(R Z4560 u36 36),(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R Z1868 u108 108),(R Z6069 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2699 u120 120),Z7364,(R Z2699 u120 120),(R Z2699 u120 120)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3861,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u88 Z1253 88) u120 120),(R Z4846 u8 8),(R (R u88 Z1253 88) u120 120),(R (R u88 Z1253 88) u120 120)⟩,⟨(R Z2221 u108 108),Z6592,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2947 57),Z7763,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4124,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1496,Z5146,Z1496,Z1496⟩,⟨Z2415,Z6836,Z2415,Z2415⟩,Z3186⟩,⟨⟨(R u74 Z716 74),Z4368,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1603,(R Z5765 u36 36),Z1603,Z1603⟩,⟨(R u82 Z2582 82),Z6999,(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3303⟩,⟨⟨(R (R Z1012 u18 18) u24 24),Z4620,(R (R Z1012 u18 18) u24 24),(R (R Z1012 u18 18) u24 24)⟩,⟨(R u101 Z1896 101),Z6100,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u56 Z2766 56),Z7388,(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3613⟩⟩,⟨⟨⟨Z184,(R Z3974 u8 8),Z184,Z184⟩,⟨(R u82 (R u74 Z1350 74) 82),(R Z4901 u8 8),(R u82 (R u74 Z1350 74) 82),(R u82 (R u74 Z1350 74) 82)⟩,⟨Z2276,(R Z6624 u104 104),Z2276,Z2276⟩,⟨(R u121 Z2979 121),Z7786,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4164,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1514,Z5191,Z1514,Z1514⟩,⟨(R u44 Z2441 44),Z6854,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3205⟩,⟨⟨(R u16 Z778 16),Z4440,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5966,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2639,Z7023,Z2639,Z2639⟩,Z3352⟩,⟨⟨(R u88 Z1034 88),Z4684,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z1959 37),Z6286,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u56 Z2810 56),Z7699,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R (R Z4012 u8 8) u36 36),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u91 Z1388 91),Z5039,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2336,Z6696,Z2336,Z2336⟩,⟨Z3096,(R Z7809 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z634,Z4260,Z634,Z634⟩,⟨Z1536,Z5403,Z1536,Z1536⟩,⟨(R (R Z2482 u104 104) u108 108),Z6877,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3251⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4502,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R Z1788 u36 36),Z6010,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u56 Z2665 56),(R Z7345 u104 104),(R u56 Z2665 56),(R u56 Z2665 56)⟩,Z3401⟩,⟨⟨(R u88 (R u82 Z1133 82) 88),(R Z4753 u8 8),(R u88 (R u82 Z1133 82) 88),(R u88 (R u82 Z1133 82) 88)⟩,⟨(R u121 Z2096 121),Z6525,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u56 Z2862 56),Z7722,(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3745⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36953 ok36953)
