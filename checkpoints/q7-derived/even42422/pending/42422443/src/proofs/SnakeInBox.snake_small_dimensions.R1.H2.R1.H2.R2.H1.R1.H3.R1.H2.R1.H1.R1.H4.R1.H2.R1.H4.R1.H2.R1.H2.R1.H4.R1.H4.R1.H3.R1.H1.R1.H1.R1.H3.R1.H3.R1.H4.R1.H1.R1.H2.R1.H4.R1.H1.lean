import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1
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
private def s31243 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408169) (lf 57349) (lf 57349)) (node (lf 8412526040113757855906) (lf 117658348077086) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12953575611) (lf 806232303759261710) (lf 12953575611) (lf 12953575611)) (node (lf 68726792429613) (lf 8191147080333092323342) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 221195) (lf 3424615) (lf 221195) (lf 221195)) (node (lf 11611185293) (lf 126458870415456) (lf 11611185293) (lf 11611185293)) (node (lf 1925315) (lf 846775148047990832) (lf 1925315) (lf 1925315)) (node (lf 17248952497) (lf 8781496943784004911136) (lf 17248952497) (lf 17248952497))) (node (node (lf 88520954929289) (lf 954870333587488792) (lf 88520954929289) (lf 88520954929289)) (node (lf 1080961229026328744) (lf 9150449844055423057960) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14967070931) (lf 6936615357632695353352) (lf 14967070931) (lf 14967070931)) (node (lf 16980599003) (lf 9445804952201567518828) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606218043535) (lf 123158725681248) (lf 122606218043535) (lf 122606218043535)) (node (lf 1531963) (lf 1135030264822464608) (lf 1531963) (lf 1531963)) (node (lf 15906676963) (lf 8191048000041778364428) (lf 15906676963) (lf 15906676963)) (lf 70926620958785))) (node (node (node (lf 1335443) (lf 3424567) (lf 1335443) (lf 1335443)) (node (lf 22542605918217) (lf 138549740404776) (lf 22542605918217) (lf 22542605918217)) (node (lf 70922862469153) (lf 1071955127135223822) (lf 70922862469153) (lf 70922862469153)) (node (lf 1957999) (lf 8781713106670514438158) (lf 1957999) (lf 1957999))) (node (node (lf 9961593105864873598986) (lf 3457393) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 26941189316623) (lf 8264916047727113371672) (lf 26941189316623) (lf 26941189316623)) (node (lf 16175079631) (lf 135802840907836) (lf 16175079631) (lf 16175079631)) (node (lf 2056403) (lf 8781442902787499622436) (lf 2056403) (lf 2056403))) (node (node (lf 120409073901723) (lf 878307491728326696) (lf 120409073901723) (lf 120409073901723)) (node (lf 11363716797751741530148) (lf 8265096202707324796972) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 69825498701855) (lf 6493974564656153624584) (lf 69825498701855) (lf 69825498701855)) (lf 8389500989)) (node (node (lf 10625756967207516225560) (lf 1080981565829988363) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723839311931) (lf 135805658841139) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892455) (lf 8707601870102859120652) (lf 1892455) (lf 1892455)) (lf 141303956119745))) (node (node (node (lf 1613957) (lf 3162439) (lf 1613957) (lf 1613957)) (node (lf 12416589993) (lf 125356003328046) (lf 12416589993) (lf 12416589993)) (node (lf 141300197695649) (lf 1071955127940530202) (lf 141300197695649) (lf 141300197695649)) (node (lf 140203773485231) (lf 882802294323019802) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147990681) (lf 3539325) (lf 12147990681) (lf 12147990681)) (node (lf 16040452263) (lf 900812294920142876) (lf 16040452263) (lf 16040452263)) (node (lf 696403) (lf 130855038509166) (lf 696403) (lf 696403)) (node (lf 16980582645) (lf 8707709976285125509168) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805813403) (lf 878307492130979886) (lf 10805813403) (lf 10805813403)) (node (lf 2023609) (lf 9298023799943902789678) (lf 2023609) (lf 2023609)) (node (lf 9371954918371161194654) (lf 8191147077034557440008) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 115457138711704186634616894)) (node (node (lf 1008911880453079192) (lf 1135039060579942512) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 139101174472891) (lf 999897532694511624) (lf 139101174472891) (lf 139101174472891)) (node (lf 16711983273) (lf 1071964472849842188) (lf 16711983273) (lf 16711983273)) (lf 3227913))) (node (node (node (lf 1122313) (lf 3277149) (lf 1122313) (lf 1122313)) (node (lf 1417261) (lf 123158187999296) (lf 1417261) (lf 1417261)) (node (lf 179227241136206) (lf 1071944679626792992) (lf 179227241136206) (lf 179227241136206)) (node (lf 1657395039200706608) (lf 6493992592248802672672) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 10671562903) (lf 13087752250) (lf 10671562903) (lf 10671562903)) (node (lf 62126769446957) (lf 9372080982320913285148) (lf 62126769446957) (lf 62126769446957)) (node (lf 8120967255) (lf 1153052358504087662) (lf 8120967255) (lf 8120967255)) (node (lf 2089207) (lf 1153029269363884092) (lf 2089207) (lf 2089207))) (node (node (lf 52228882915343) (lf 1116999922454822970) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543145) (lf 1117002671636545600) (lf 4362543145) (lf 4362543145)) (node (lf 15101321377) (lf 8781713103371979554824) (lf 15101321377) (lf 15101321377)) (lf 70927023841393)) (node (node (lf 55528894308389) (lf 94568469331996) (lf 55528894308389) (lf 55528894308389)) (node (lf 7084401006900703232156) (lf 1112479277309526028) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13355992209000642732130) (lf 6493974567954688507918) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3162395)))) (node (node (node (node (lf 155655) (lf 3178801) (lf 155655) (lf 155655)) (node (lf 8412526040113757855876) (lf 138549069316126) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12819325103) (lf 806241099852414990) (lf 12819325103) (lf 12819325103)) (node (lf 13429788191944845590572) (lf 882808890587578382) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1206988891270258698) (lf 3195245) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 15906218125) (lf 139653010145376) (lf 15906218125) (lf 15906218125)) (node (lf 778319) (lf 107763951657008) (lf 778319) (lf 778319)) (node (lf 958563) (lf 1071964474192019488) (lf 958563) (lf 958563))) (node (node (lf 101715631349897) (lf 1080971123154092056) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466419) (lf 1117002670025932840) (lf 1466419) (lf 1466419)) (node (lf 16846119067) (lf 8781289765007005958152) (lf 16846119067) (lf 16846119067)) (lf 17114816699)) (node (node (lf 8191210140627843104918) (lf 136352865214584) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559963) (lf 8265105231896812109908) (lf 105016045559963) (lf 105016045559963)) (node (lf 125909316706469) (lf 6051252709085342334988) (lf 125909316706469) (lf 125909316706469)) (lf 141304359002353))) (node (node (node (lf 1089541) (lf 3359035) (lf 1089541) (lf 1089541)) (node (lf 10920724719606218145828) (lf 13423181868) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115691421873) (lf 1152999578523328526) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826572574767) (lf 6493974574551758274586) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 113260302033030) (lf 3424627) (lf 113260302033030) (lf 113260302033030)) (node (lf 61026184060943) (lf 1008916277895102488) (lf 61026184060943) (lf 61026184060943)) (node (lf 16107815112) (lf 1071960077420576828) (lf 16107815112) (lf 16107815112)) (node (lf 9224480056518695862450) (lf 9445579732637779984420) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 981886983818403986) (lf 1080971124227833896) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 134702591025317) (lf 9150593961442522431532) (lf 134702591025317) (lf 134702591025317)) (node (lf 105784551419033653416149022) (lf 8707583853505326350344) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224719085)) (node (node (lf 123705863954589) (lf 1080987068958376032) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738221977645) (lf 1112467182413004808) (lf 35738221977645) (lf 35738221977645)) (node (lf 16040911015) (lf 882802293383495692) (lf 16040911015) (lf 16040911015)) (lf 9482770506746634698944))) (node (node (node (lf 1543577607) (lf 3342663) (lf 1543577607) (lf 1543577607)) (node (lf 11745468579) (lf 139649654702126) (lf 11745468579) (lf 11745468579)) (node (lf 9445602264933595545760) (lf 806241101060374560) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9372026984762366017710) (lf 9445525683944693301274) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 810733705035399300) (lf 3473791) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 131403384938639) (lf 9297996768450533867548) (lf 131403384938639) (lf 131403384938639)) (node (lf 134154714497220) (lf 140754065850496) (lf 134154714497220) (lf 134154714497220)) (node (lf 16980549861) (lf 1062957276011003952) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684861595) (lf 878307492533633076) (lf 12684861595) (lf 12684861595)) (node (lf 1564839) (lf 900822192135553076) (lf 1564839) (lf 1564839)) (node (lf 1843297) (lf 882808890184925192) (lf 1843297) (lf 1843297)) (lf 141304358985919)) (node (node (lf 6644080675) (lf 1144052856904466556) (lf 6644080675) (lf 6644080675)) (node (lf 103916399599773) (lf 1071931485487259656) (lf 103916399599773) (lf 103916399599773)) (node (lf 16174882985) (lf 9445732841830971326476) (lf 16174882985) (lf 16174882985)) (lf 3178765))) (node (node (node (lf 9740061028098481635332) (lf 3211615) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350157) (lf 138551351017536) (lf 33538393350157) (lf 33538393350157)) (node (lf 1646789) (lf 1153057305031344160) (lf 1646789) (lf 1646789)) (node (lf 17248952559) (lf 8707601881097975398432) (lf 17248952559) (lf 17248952559))) (node (node (lf 14429642899) (lf 14362894422) (lf 14429642899) (lf 14429642899)) (node (lf 11216124835161333678124) (lf 9371909846634584522782) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510256153) (lf 6051162634893771505672) (lf 6510256153) (lf 6510256153)) (node (lf 13872528070710259515448) (lf 8781713131959281877052) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 88521357615255) (lf 954870336271843392) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639529) (lf 9298167925027583557696) (lf 8120639529) (lf 8120639529)) (node (lf 1859683) (lf 6051171644292049518604) (lf 1859683) (lf 1859683)) (lf 70927023808609)) (node (node (lf 88255274378863047984037892) (lf 123155772080156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9298023808193998979228) (lf 1112492471449255948) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1941739) (lf 8707583856803861233678) (lf 1941739) (lf 1941739)) (lf 3326235)))) (node (node (node (node (lf 9518673074317735018500) (lf 3326257) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11342766243) (lf 98967321215016) (lf 11342766243) (lf 11342766243)) (node (lf 17114325167) (lf 107764153171982) (lf 17114325167) (lf 17114325167)) (node (lf 132507057823917) (lf 9445579720543152078862) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10470137988) (lf 3342701) (lf 10470137988) (lf 10470137988)) (node (lf 130304812916909) (lf 136355548954736) (lf 130304812916909) (lf 130304812916909)) (node (lf 6375989263) (lf 1062947930162167856) (lf 6375989263) (lf 6375989263)) (node (lf 2056437) (lf 9445732852826087604256) (lf 2056437) (lf 2056437))) (node (node (lf 32437673615379) (lf 1026927927893983260) (lf 32437673615379) (lf 32437673615379)) (node (lf 417811) (lf 9298167911833444024360) (lf 417811) (lf 417811)) (node (lf 1567320846489043028) (lf 6493947543058389352456) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 2072701)) (node (node (lf 1318945) (lf 1008922877850550356) (lf 1318945) (lf 1318945)) (node (lf 138001394393243) (lf 9371954913417183887446) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443547845) (lf 8191075021639542636556) (lf 16443547845) (lf 16443547845)) (lf 141304358904033))) (node (node (node (lf 9463472261) (lf 3277117) (lf 9463472261) (lf 9463472261)) (node (lf 11879653543) (lf 138550008840236) (lf 11879653543) (lf 11879653543)) (node (lf 141300197744801) (lf 1112485875318915098) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291503) (lf 8707583863400931000346) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 12819243183) (lf 7896161310237346398232) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 1153057306910392380) (lf 14430150867) (lf 14430150867)) (node (lf 8121131093) (lf 1153029267753271332) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537319477275) (lf 878307491996762156) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857885867424759972) (lf 6862999539014284247086) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025195735) (lf 6936714436824497684488) (lf 123710025195735) (lf 123710025195735)) (lf 9445872513900345131196)) (node (node (lf 106113677893785) (lf 1080989267981631588) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570810925) (lf 1112477078017802248) (lf 68723570810925) (lf 68723570810925)) (node (lf 15504023721) (lf 9445525676248111906828) (lf 15504023721) (lf 15504023721)) (lf 3195139))) (node (node (node (lf 2617368583) (lf 3260747) (lf 2617368583) (lf 2617368583)) (node (lf 15772115117) (lf 138550545711156) (lf 15772115117) (lf 15772115117)) (node (lf 1614019) (lf 107762877358112) (lf 1614019) (lf 1614019)) (node (lf 1974385) (lf 999906879751307290) (lf 1974385) (lf 1974385))) (node (node (lf 954862087519223940) (lf 3309953) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 26941189365801) (lf 8855446047466539712540) (lf 26941189365801) (lf 26941189365801)) (node (lf 712727) (lf 1112519964743286878) (lf 712727) (lf 712727)) (node (lf 16443547829) (lf 8781650074967428808752) (lf 16443547829) (lf 16443547829))) (node (node (lf 103914654638221) (lf 1035935128759353396) (lf 103914654638221) (lf 103914654638221)) (node (lf 2023591) (lf 963880283500363828) (lf 2023591) (lf 2023591)) (node (lf 8657838175) (lf 9445579717244617195528) (lf 8657838175) (lf 8657838175)) (lf 140203773386943)) (node (node (lf 1368227) (lf 13423018008) (lf 1368227) (lf 1368227)) (node (lf 106115557138589) (lf 1153057303420731400) (lf 106115557138589) (lf 106115557138589)) (node (lf 1080990369708572840) (lf 5903651735997144842254) (lf 1080990369708572840) (lf 1080990369708572840)) (lf 3293453))) (node (node (node (lf 756688309476966532) (lf 3318163) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 59927477723173) (lf 16107765872) (lf 59927477723173) (lf 59927477723173)) (node (lf 745551) (lf 107764153352228) (lf 745551) (lf 745551)) (node (lf 16175194289) (lf 882802294725672992) (lf 16175194289) (lf 16175194289))) (node (node (lf 7895918115861830975622) (lf 16107724912) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 9150368779262130241576) (lf 132503030849709) (lf 132503030849709)) (node (lf 12691900407449786155032) (lf 8190984947447971807240) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 1153058410315284664) (lf 1071978770259099742) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 88521357582479) (lf 1035935129564659776) (lf 88521357582479) (lf 88521357582479)) (node (lf 12416622745) (lf 9298276011418640646208) (lf 12416622745) (lf 12416622745)) (node (lf 8634112179769926238370) (lf 8707502790911056789516) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70926889590897)) (node (node (lf 95119098552483) (lf 139648446742556) (lf 95119098552483) (lf 95119098552483)) (node (lf 4362592287) (lf 1112511163147206668) (lf 4362592287) (lf 4362592287)) (node (lf 1925347) (lf 6936714440123032567822) (lf 1925347) (lf 1925347)) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3473717) (lf 1597573) (lf 1597573)) (node (lf 11745419427) (lf 123156577386536) (lf 11745419427) (lf 11745419427)) (node (lf 35738221944865) (lf 999897533097164814) (lf 35738221944865) (lf 35738221944865)) (node (lf 1080994218402152620) (lf 1153029266276876302) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 139654620758136) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695887) (lf 1112519961656279088) (lf 1695887) (lf 1695887)) (node (lf 2056439) (lf 6936768495413189017636) (lf 2056439) (lf 2056439))) (node (node (lf 85232590957988797898440714) (lf 963877533244899358) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466515) (lf 9372080988917983051816) (lf 1466515) (lf 1466515)) (node (lf 1567320846488993820) (lf 8707556831907562078216) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926889492541)) (node (node (lf 53330676293657) (lf 1135023667417153620) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548349) (lf 9372063014101892137072) (lf 1548349) (lf 1548349)) (node (lf 134706081079461) (lf 6493992581253686394892) (lf 134706081079461) (lf 134706081079461)) (lf 141304224751841))) (node (node (node (lf 1155205) (lf 3408193) (lf 1155205) (lf 1155205)) (node (lf 11879653541) (lf 105564793733166) (lf 11879653541) (lf 11879653541)) (node (lf 141300197728433) (lf 1112511164086730778) (lf 141300197728433) (lf 141300197728433)) (node (lf 140203907735783) (lf 882795697253154842) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1728659) (lf 3187075) (lf 1728659) (lf 1728659)) (node (lf 105015240155279) (lf 9150548914451132366872) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 129755526881388) (lf 14430134419) (lf 14430134419)) (node (lf 8389566517) (lf 8781713118765142343716) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477261) (lf 1080971124496269356) (lf 33537319477261) (lf 33537319477261)) (node (lf 1515699) (lf 7084387489496965791790) (lf 1515699) (lf 1515699)) (node (lf 140202833862863) (lf 8781388844198808289288) (lf 140202833862863) (lf 140202833862863)) (lf 1153060609204256956)) (node (node (lf 864779649745649816) (lf 1080990367493259366) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 95509714830349899516968988) (lf 846775145363636232) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 16712081637) (lf 8781496932788888633356) (lf 16712081637) (lf 16712081637)) (lf 3547567))) (node (node (node (lf 11208302727) (lf 3277145) (lf 11208302727) (lf 11208302727)) (node (lf 128654538801314) (lf 136351925076026) (lf 128654538801314) (lf 128654538801314)) (node (lf 1026937276696404162) (lf 999897534305124384) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 70926084186161) (lf 8707863086577828479002) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 2080563219) (lf 13087604776) (lf 2080563219) (lf 2080563219)) (node (lf 62125695688745) (lf 8855464061865049227292) (lf 62125695688745) (lf 62125695688745)) (node (lf 135254830145686) (lf 1071986465699643500) (lf 135254830145686) (lf 135254830145686)) (node (lf 1040503) (lf 9445804919216218685488) (lf 1040503) (lf 1040503))) (node (node (lf 18144022454287) (lf 1144021519816441908) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362543157) (lf 9150449853951027707962) (lf 4362543157) (lf 4362543157)) (node (lf 794657) (lf 1153029265874223112) (lf 794657) (lf 794657)) (lf 9445881518900173848766)) (node (node (lf 55528088969251) (lf 131951596797976) (lf 55528088969251) (lf 55528088969251)) (node (lf 139101174472861) (lf 1112473779751305228) (lf 139101174472861) (lf 139101174472861)) (node (lf 1925227) (lf 882790198889627662) (lf 1925227) (lf 1925227)) (lf 3244303))) (node (node (node (lf 900812294652502150) (lf 3457381) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12685025453) (lf 131955623329876) (lf 12685025453) (lf 12685025453)) (node (lf 1695939) (lf 1112518861339328548) (lf 1695939) (lf 1695939)) (node (lf 17248952557) (lf 9445525687243228184608) (lf 17248952557) (lf 17248952557))) (node (node (lf 2214797321) (lf 878288798956634136) (lf 2214797321) (lf 2214797321)) (node (lf 106114751766697) (lf 9297969753449839362088) (lf 106114751766697) (lf 106114751766697)) (node (lf 745555) (lf 5682236760618164142088) (lf 745555) (lf 745555)) (node (lf 8389615675) (lf 1153052359644938350) (lf 8389615675) (lf 8389615675))) (node (node (lf 87421577519247) (lf 1144021520621748288) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711688377) (lf 1080981571735781462) (lf 16711688377) (lf 16711688377)) (node (lf 1603345246266892386) (lf 6051225687487578062860) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 70926889525313)) (node (node (lf 125906229469349) (lf 98966650126366) (lf 125906229469349) (lf 125906229469349)) (node (lf 8523341883) (lf 1071955127001006092) (lf 8523341883) (lf 8523341883)) (node (lf 68726792478765) (lf 8781388847497343172622) (lf 68726792478765) (lf 68726792478765)) (lf 3195173))))) (node (node (node (node (node (lf 90117) (lf 3424553) (lf 90117) (lf 90117)) (node (lf 8412490009117514285188) (lf 123155906297886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12953575599) (lf 1112477078420455438) (lf 12953575599) (lf 12953575599)) (node (lf 13429788193594314408036) (lf 8707655914397899292686) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 3539303) (lf 1155085) (lf 1155085)) (node (lf 15906218149) (lf 131956428636256) (lf 15906218149) (lf 15906218149)) (node (lf 1925339) (lf 1112492473865175088) (lf 1925339) (lf 1925339)) (node (lf 1974449) (lf 9445579730438756728864) (lf 1974449) (lf 1974449))) (node (node (lf 10805780617) (lf 963877532842246168) (lf 10805780617) (lf 10805780617)) (node (lf 1080969475564880044) (lf 9298023796645367906344) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16846151899) (lf 882783601417109512) (lf 16846151899) (lf 16846151899)) (lf 16980598971)) (node (node (lf 122608365592719) (lf 125357748936804) (lf 122608365592719) (lf 122608365592719)) (node (lf 11585104751533025091634) (lf 1117024662405972080) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15369789637) (lf 8707556834106585333772) (lf 15369789637) (lf 15369789637)) (lf 70926084087873))) (node (node (node (lf 1597587) (lf 3473719) (lf 1597587) (lf 1597587)) (node (lf 26940786663433) (lf 139649252048936) (lf 26940786663433) (lf 26940786663433)) (node (lf 96716463925156082222497824) (lf 1112519959374577678) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 69826572574827) (lf 9445795893325266255886) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 81605370723245044522893318) (lf 3482023) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 61026184060967) (lf 9150359763266782461976) (lf 61026184060967) (lf 61026184060967)) (node (lf 16175079625) (lf 1062952878165819452) (lf 16175079625) (lf 16175079625)) (node (lf 2056371) (lf 882808892063973412) (lf 2056371) (lf 2056371))) (node (node (lf 837756402579759250) (lf 109964250382376) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 103916265447589) (lf 9150539918246993887276) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825364451359) (lf 6936696422425988169736) (lf 69825364451359) (lf 69825364451359)) (lf 114852675792889672658419772)) (node (node (lf 10625756967207516209176) (lf 1080981571400237142) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570860085) (lf 806221308240166920) (lf 68723570860085) (lf 68723570860085)) (node (lf 7449927779) (lf 8781388846397831544844) (lf 7449927779) (lf 7449927779)) (lf 141303419248833))) (node (node (node (lf 13221798021) (lf 3211591) (lf 13221798021) (lf 13221798021)) (node (lf 11879653513) (lf 126455514972206) (lf 11879653513) (lf 11879653513)) (node (lf 141300197630113) (lf 1112519960179884058) (lf 141300197630113) (lf 141300197630113)) (node (lf 140203773452463) (lf 8191147086930162090010) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295474329) (lf 3359103) (lf 14295474329) (lf 14295474329)) (node (lf 12819226767) (lf 900814493943431196) (lf 12819226767) (lf 12819226767)) (node (lf 958549) (lf 130855038017646) (lf 958549) (lf 958549)) (node (lf 16712114405) (lf 8781496952580097933360) (lf 16712114405) (lf 16712114405))) (node (node (lf 88521223397517) (lf 1080971124630487086) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 9150620984139798331438) (lf 1564851) (lf 1564851)) (node (lf 9371954918371161129118) (lf 8707655911099364409352) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 115457101795695841518534718)) (node (node (lf 1008911880453062808) (lf 1144046259834699888) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 103916399665325) (lf 1112511162878771208) (lf 103916399665325) (lf 103916399665325)) (node (lf 15369576617) (lf 1153029266142658572) (lf 15369576617) (lf 15369576617)) (lf 3260681))) (node (node (node (lf 9740061028098481635332) (lf 3293533) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 33538393350181) (lf 126456722931776) (lf 33538393350181) (lf 33538393350181)) (node (lf 179226167328774) (lf 1071955128343183392) (lf 179226167328774) (lf 179226167328774)) (node (lf 16175194349) (lf 6936714450018637217824) (lf 16175194349) (lf 16175194349))) (node (node (lf 10268893319) (lf 13087801408) (lf 10268893319) (lf 10268893319)) (node (lf 62126769446953) (lf 7896071241543333707806) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510272537) (lf 5239505895649074839560) (lf 6510272537) (lf 6510272537)) (node (lf 2023655) (lf 8707863105269526151228) (lf 2023655) (lf 2023655))) (node (node (lf 52231030431759) (lf 1135014320964337722) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362543129) (lf 1135017070146060352) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490593) (lf 9445795890026731372552) (lf 141302345490593) (lf 141302345490593)) (lf 70927023841377)) (node (node (lf 55528894341157) (lf 105563585773596) (lf 55528894341157) (lf 55528894341157)) (node (lf 9298023808194401697964) (lf 806241099718197260) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16040960235) (lf 6936696425724523053070) (lf 16040960235) (lf 16040960235)) (lf 3195163)))) (node (node (node (node (lf 286727) (lf 3211569) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 139648580960286) (lf 3154452519) (lf 3154452519)) (node (lf 12819325087) (lf 1112485874513608718) (lf 12819325087) (lf 12819325087)) (node (lf 13429788193594314358828) (lf 8191201123528620867598) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 9887652997285959254020) (lf 3244397) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103915728511141) (lf 126459138850916) (lf 103915728511141) (lf 103915728511141)) (node (lf 909391) (lf 135802840809520) (lf 909391) (lf 909391)) (node (lf 1007715) (lf 1153029267484835872) (lf 1007715) (lf 1007715))) (node (node (lf 828750302635278472) (lf 1116999920173121560) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 434227) (lf 1135017068535447592) (lf 434227) (lf 434227)) (node (lf 1126021967331868826) (lf 9445372551661757775880) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 16846250171)) (node (node (lf 8191210140627843104910) (lf 138551888470140) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138001528627387) (lf 9150548947436481200212) (lf 138001528627387) (lf 138001528627387)) (node (lf 16443613413) (lf 6493974566855176880140) (lf 16443613413) (lf 16443613413)) (lf 141304359002337))) (node (node (node (lf 872488965) (lf 3391803) (lf 872488965) (lf 872488965)) (node (lf 10920724715757726105608) (lf 123156845821996) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 106115691421857) (lf 806232304564568090) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438324327) (lf 6936696432321592819738) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 113261375774854) (lf 3252619) (lf 113261375774854) (lf 113261375774854)) (node (lf 61026049777679) (lf 1080973871933161496) (lf 61026049777679) (lf 61026049777679)) (node (lf 16107962574) (lf 1153024867290284083) (lf 16107962574) (lf 16107962574)) (node (lf 2007157) (lf 999906880422395940) (lf 2007157) (lf 2007157))) (node (node (lf 981886983952621714) (lf 1116999921246863400) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12685058213) (lf 9298167914032467279916) (lf 12685058213) (lf 12685058213)) (node (lf 105785658228184424664186910) (lf 8781370829800298774536) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 141304224653501)) (node (node (lf 106113677910169) (lf 1117015865977405536) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738221977629) (lf 806229004821676040) (lf 35738221977629) (lf 35738221977629)) (node (lf 1108016365720846502) (lf 8191147079233580695564) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 9482770504547611443392))) (node (node (node (lf 2617319431) (lf 3162443) (lf 2617319431) (lf 2617319431)) (node (lf 12550791341) (lf 102266661453876) (lf 12550791341) (lf 12550791341)) (node (lf 9445602264933595480224) (lf 1112485875721568288) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8855513644349823500462) (lf 882808891392884762) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 954848893111255172) (lf 3539327) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 131404458745999) (lf 9298023790048298139676) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 1062971569863491678) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 1071964475265761328) (lf 16980549845) (lf 16980549845))) (node (node (lf 103914386186381) (lf 954870335466537012) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564823) (lf 8265006135112823734324) (lf 1564823) (lf 1564823)) (node (lf 794719) (lf 8191201120230085984264) (lf 794719) (lf 794719)) (lf 141304358887647)) (node (node (lf 11208532131) (lf 92369177608216) (lf 11208532131) (lf 11208532131)) (node (lf 139100906021037) (lf 1071955126732570632) (lf 139100906021037) (lf 139100906021037)) (node (lf 16711753897) (lf 8781713105571002810380) (lf 16711753897) (lf 16711753897)) (lf 3195149))) (node (node (node (lf 1188972293469052934) (lf 3244383) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 59927477755949) (lf 139650862661696) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490495625) (lf 806241101328810020) (lf 13490495625) (lf 13490495625)) (node (lf 1974511) (lf 8781388857392947822624) (lf 1974511) (lf 1974511))) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (node (lf 11216124835161333678120) (lf 8264916056523206393896) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120868889) (lf 6493884492663606050824) (lf 8120868889) (lf 8120868889)) (node (lf 17249018101) (lf 9445795918614033694780) (lf 17249018101) (lf 17249018101))) (node (node (lf 88521357615247) (lf 963877535526600768) (lf 88521357615247) (lf 88521357615247)) (node (lf 8120639513) (lf 9371981922920320254016) (lf 8120639513) (lf 8120639513)) (node (lf 6913040483) (lf 6493893502061884063756) (lf 6913040483) (lf 6913040483)) (lf 70927023808577)) (node (node (lf 88255274414891845003001860) (lf 131951865233436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1564735) (lf 107764153155596) (lf 1564735) (lf 1564735)) (node (lf 16040943843) (lf 8781370833098833657870) (lf 16040943843) (lf 16040943843)) (lf 3440927)))) (node (node (node (node (lf 1106053) (lf 3375413) (lf 1106053) (lf 1106053)) (node (lf 11745435815) (lf 102265856147496) (lf 11745435815) (lf 11745435815)) (node (lf 17114325151) (lf 107761669955598) (lf 17114325151) (lf 17114325151)) (node (lf 139104396091565) (lf 999906878946000910) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11543879812) (lf 3162479) (lf 11543879812) (lf 11543879812)) (node (lf 130304007577741) (lf 138554572243056) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449731087) (lf 1112518862144634928) (lf 7449731087) (lf 7449731087)) (node (lf 2007267) (lf 8781713116566119088160) (lf 2007267) (lf 2007267))) (node (node (lf 50029859659795) (lf 1080971123422527516) (lf 50029859659795) (lf 50029859659795)) (node (lf 1482931) (lf 9371954888128416448552) (lf 1482931) (lf 1482931)) (node (lf 1567305452923551772) (lf 6936669400828223897608) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70926889607277)) (node (node (lf 35736342749209) (lf 1026937276360065108) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819325083) (lf 9372026971011221946454) (lf 12819325083) (lf 12819325083)) (node (lf 16443547813) (lf 8707583855704349605900) (lf 16443547813) (lf 16443547813)) (lf 141304358904001))) (node (node (node (lf 1122437) (lf 3309885) (lf 1122437) (lf 1122437)) (node (lf 11342766217) (lf 139649520484396) (lf 11342766217) (lf 11342766217)) (node (lf 106115557171377) (lf 107764153270298) (lf 106115557171377) (lf 106115557171377)) (node (lf 110620845065368920025317422) (lf 8781370839695903424538) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 11879702671) (lf 8265096191712208519192) (lf 11879702671) (lf 11879702671)) (node (lf 14698586323) (lf 122058945486942) (lf 14698586323) (lf 14698586323)) (node (lf 8121131061) (lf 8707863092075386617892) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214830107) (lf 109964250415148) (lf 2214830107) (lf 2214830107)) (node (lf 466983) (lf 7084360467899201519662) (lf 466983) (lf 466983)) (node (lf 140202833862875) (lf 882795696045195272) (lf 140202833862875) (lf 140202833862875)) (lf 1153060609606975676)) (node (node (lf 123705863938201) (lf 1117018065000661092) (lf 123705863938201) (lf 123705863938201)) (node (lf 95507501207548606221221916) (lf 1112479277041090568) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 16711999689) (lf 882808890453360652) (lf 16711999689) (lf 16711999689)) (lf 3227907))) (node (node (node (lf 122887) (lf 3293515) (lf 122887) (lf 122887)) (node (lf 12550791331) (lf 105565599039546) (lf 12550791331) (lf 12550791331)) (node (lf 1728707) (lf 107764153319456) (lf 1728707) (lf 1728707)) (node (lf 70926084202605) (lf 1062957274534608922) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 954862087519273092) (lf 13087473688) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 35737416622125) (lf 9150593952646429409308) (lf 35737416622125) (lf 35737416622125)) (node (lf 135254830145746) (lf 1153043562411065438) (lf 135254830145746) (lf 135254830145746)) (node (lf 16443416757) (lf 9445732861622180626480) (lf 16443416757) (lf 16443416757))) (node (node (lf 12684861581) (lf 1080971125033140276) (lf 12684861581) (lf 12684861581)) (node (lf 2023575) (lf 1135017069340753972) (lf 2023575) (lf 2023575)) (node (lf 6510338081) (lf 999906878543347720) (lf 6510338081) (lf 6510338081)) (lf 9445881521099734106334)) (node (node (lf 1859747) (lf 117657945423896) (lf 1859747) (lf 1859747)) (node (lf 139101174472885) (lf 806222408020246540) (lf 139101174472885) (lf 139101174472885)) (node (lf 1117019166727536808) (lf 6051225688587089690638) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3326221))) (node (node (node (lf 900803497552822404) (lf 3342687) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926403915789) (lf 16644636792) (lf 59926403915789) (lf 59926403915789)) (node (lf 876623) (lf 135802840711204) (lf 876623) (lf 876623)) (node (lf 17248952557) (lf 8191147090228696973344) (lf 17248952557) (lf 17248952557))) (node (node (lf 1253401) (lf 16644595832) (lf 1253401) (lf 1253401)) (node (lf 106114751783081) (lf 9297942731852075089960) (lf 106114751783081) (lf 106114751783081)) (node (lf 1549304248956256280) (lf 8707493781512778776584) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2056315) (lf 1153043563551916126) (lf 2056315) (lf 2056315))) (node (node (lf 105014166282383) (lf 1080971125838446656) (lf 105014166282383) (lf 105014166282383)) (node (lf 16711622837) (lf 9372062987713613070400) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 8781289767206029213708) (lf 1876069) (lf 1876069)) (lf 70926889590881)) (node (node (lf 99517413531813) (lf 92369580261406) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523358271) (lf 1062947927746248716) (lf 8523358271) (lf 8523358271)) (node (lf 2056427) (lf 882795696447848462) (lf 2056427) (lf 2056427)) (lf 3244321)))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 1204359) (lf 1204359)) (node (lf 11745419399) (lf 125355600674856) (lf 11745419399) (lf 11745419399)) (node (lf 70922862567473) (lf 999877190588547086) (lf 70922862567473) (lf 70922862567473)) (node (lf 1135039063399415980) (lf 8707863079980758712334) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 9961448981879698046982) (lf 3309935) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 130304812884109) (lf 139654889193596) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040845519) (lf 1153019922709741616) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 882802294994108452) (lf 2023651) (lf 2023651))) (node (node (lf 120407194837147) (lf 1080971123556745246) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 8781343808202534502408) (lf 1826911) (lf 1826911)) (lf 8658067517)) (node (node (lf 10625612834976808796184) (lf 1008923970718318603) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738222026805) (lf 9372081028500401651824) (lf 35738222026805) (lf 35738222026805)) (node (lf 130307497435301) (lf 6936714439023520940044) (lf 130307497435301) (lf 130307497435301)) (lf 141304224751809))) (node (node (node (lf 11074117765) (lf 3440961) (lf 11074117765) (lf 11074117765)) (node (lf 101716168319113) (lf 13423198254) (lf 101716168319113) (lf 101716168319113)) (node (lf 141300197728417) (lf 1062947928685772826) (lf 141300197728417) (lf 141300197728417)) (node (lf 132507192058031) (lf 8191093043734633545754) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537345171) (lf 3219847) (lf 10537345171) (lf 10537345171)) (node (lf 131404458762415) (lf 9150593950447406153752) (lf 131404458762415) (lf 131404458762415)) (node (lf 14698569875) (lf 129755526389868) (lf 14698569875) (lf 14698569875)) (node (lf 7852564565) (lf 9445795905419894161444) (lf 7852564565) (lf 7852564565))) (node (node (lf 2214830093) (lf 1116999921515298860) (lf 2214830093) (lf 2214830093)) (node (lf 1564857) (lf 9150422825756193669166) (lf 1564857) (lf 1564857)) (node (lf 140202833862815) (lf 9445471630853560107016) (lf 140202833862815) (lf 140202833862815)) (lf 2089087)) (node (node (lf 1008894837821505688) (lf 1117019164512288870) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 106115557187765) (lf 1112492471180820488) (lf 106115557187765) (lf 106115557187765)) (node (lf 16175112393) (lf 9445579719443640451084) (lf 16175112393) (lf 16175112393)) (lf 3383707))) (node (node (node (lf 10134610055) (lf 3178845) (lf 10134610055) (lf 10134610055)) (node (lf 128655344124076) (lf 138550948364346) (lf 128655344124076) (lf 128655344124076)) (node (lf 954873085387358340) (lf 1112511164489383968) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1657395039200723052) (lf 8781650062872800903194) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 5838659603) (lf 13087637548) (lf 5838659603) (lf 5838659603)) (node (lf 62126769446959) (lf 9298239962830412316700) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510272597) (lf 1071986461673111660) (lf 6510272597) (lf 6510272597)) (node (lf 974951) (lf 999906882033008700) (lf 974951) (lf 974951))) (node (node (lf 52229017165851) (lf 878307492936286266) (lf 52229017165851) (lf 52229017165851)) (node (lf 3825639465) (lf 9371810782835944980538) (lf 3825639465) (lf 3825639465)) (node (lf 8657838113) (lf 8707863076682223829000) (lf 8657838113) (lf 8657838113)) (lf 9408965512754617893054)) (node (node (lf 29140078370853) (lf 136349643374616) (lf 29140078370853) (lf 29140078370853)) (node (lf 103915996946589) (lf 806232303625043980) (lf 103915996946589) (lf 103915996946589)) (node (lf 7449976939) (lf 8707556835206096961550) (lf 7449976939) (lf 7449976939)) (lf 3260687))) (node (node (node (lf 900812294652502148) (lf 3539301) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686285) (lf 123159664394326) (lf 11879686285) (lf 11879686285)) (node (lf 1794255) (lf 1071946878650048548) (lf 1794255) (lf 1794255)) (node (lf 141303419347121) (lf 882808891795537952) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3825410057) (lf 878294296514854936) (lf 3825410057) (lf 3825410057)) (node (lf 132503030833321) (lf 7084387486198430908456) (lf 132503030833321) (lf 132503030833321)) (node (lf 1007707) (lf 5903597689503081414664) (lf 1007707) (lf 1007707)) (node (lf 8523833403) (lf 8781713150650979549278) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014032031887) (lf 116561655914580) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416524441) (lf 1117010368754810966) (lf 12416524441) (lf 12416524441)) (node (lf 13134604257418382426148) (lf 6493947545257412608012) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70926889394241)) (node (node (lf 125905424130181) (lf 102265185058846) (lf 125905424130181) (lf 125905424130181)) (node (lf 4228243487) (lf 1112519959240359948) (lf 4228243487) (lf 4228243487)) (node (lf 68727060930661) (lf 9445471634152094990350) (lf 68727060930661) (lf 68727060930661)) (lf 3227941))))) (node (node (node (node (node (lf 155653) (lf 3457321) (lf 155653) (lf 155653)) (node (lf 8412526037914533249156) (lf 131951999451166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12953575583) (lf 806234502782550030) (lf 12953575583) (lf 12953575583)) (node (lf 13429734148749317144620) (lf 8781442890692871716878) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1206980094170578948) (lf 3457387) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12684992653) (lf 136354475212896) (lf 12684992653) (lf 12684992653)) (node (lf 128657491869890) (lf 107763951099952) (lf 128657491869890) (lf 128657491869890)) (node (lf 17248952497) (lf 999906880153960480) (lf 17248952497) (lf 17248952497))) (node (node (lf 12416458905) (lf 1008913529116033048) (lf 12416458905) (lf 12416458905)) (node (lf 1080969475564880040) (lf 9371810772940340330536) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14967070875) (lf 8190993954647226564616) (lf 14967070875) (lf 14967070875)) (lf 17114816747)) (node (node (lf 7010483411371519295630) (lf 126457260564582) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 11585104751532957909018) (lf 1135039060915486832) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 130307497681093) (lf 8781343810401557757964) (lf 130307497681093) (lf 130307497681093)) (lf 116061638510497148122693696))) (node (node (node (lf 1597603) (lf 3506487) (lf 1597603) (lf 1597603)) (node (lf 26940786647049) (lf 95669054717996) (lf 26940786647049) (lf 26940786647049)) (node (lf 96718788228421268288241712) (lf 1152999578522771470) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 69826572574823) (lf 9445804900524521013262) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 96217938911367) (lf 3359091) (lf 96217938911367) (lf 96217938911367)) (node (lf 34637904994319) (lf 9150395792063801491480) (lf 34637904994319) (lf 34637904994319)) (node (lf 131956429406408) (lf 1112518862949941308) (lf 131956429406408) (lf 131956429406408)) (node (lf 1859763) (lf 8191201135623248773156) (lf 1859763) (lf 1859763))) (node (node (lf 981871590655615122) (lf 954870334661230632) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12685090997) (lf 8412724198492798189612) (lf 12685090997) (lf 12685090997)) (node (lf 69825364418591) (lf 882793497021906952) (lf 69825364418591) (lf 69825364418591)) (lf 141304224768237)) (node (node (lf 88521357631641) (lf 1117010368419266646) (lf 88521357631641) (lf 88521357631641)) (node (lf 68723570860077) (lf 1112466082901360648) (lf 68723570860077) (lf 68723570860077)) (node (lf 13208400242012121219110) (lf 9445471633052583362572) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 9482770506747171700960))) (node (node (node (lf 1105927) (lf 3227975) (lf 1105927) (lf 1105927)) (node (lf 12416524425) (lf 131953073193006) (lf 12416524425) (lf 12416524425)) (node (lf 7121298999747529801888) (lf 806234503990509600) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140203773255855) (lf 8707655920994969059354) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12147990661) (lf 3383707) (lf 12147990661) (lf 12147990661)) (node (lf 16040583343) (lf 7895981168451274506268) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 135805659545710) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 9445579739234849751088) (lf 16712114389) (lf 16712114389))) (node (node (lf 103914654638235) (lf 1116999921649516590) (lf 103914654638235) (lf 103914654638235)) (node (lf 1466535) (lf 9298194936729743179822) (lf 1466535) (lf 1466535)) (node (lf 9371954918370892693662) (lf 8781442887394336833544) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358985967)) (node (node (lf 1335331) (lf 1135043458626453624) (lf 1335331) (lf 1335331)) (node (lf 103916399665309) (lf 1062947927477813256) (lf 103916399665309) (lf 103916399665309)) (node (lf 16712081609) (lf 8707863078881247084556) (lf 16712081609) (lf 16712081609)) (lf 3293449))) (node (node (node (lf 1188963496369373188) (lf 3342685) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941055082509) (lf 131954281152576) (lf 26941055082509) (lf 26941055082509)) (node (lf 179227241070598) (lf 1112519960582537248) (lf 179227241070598) (lf 179227241070598)) (node (lf 141303419363565) (lf 882795697655808032) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14429659287) (lf 1638595) (lf 14429659287) (lf 14429659287)) (node (lf 11215908654132681343016) (lf 8486466131094915432478) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 8120885273) (lf 5682227753418909384712) (lf 8120885273) (lf 8120885273)) (node (lf 2023639) (lf 8781650081564498575420) (lf 2023639) (lf 2023639))) (node (node (lf 86441664369572614550798358) (lf 1144021520219095098) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8120705081) (lf 8265105220901695832128) (lf 8120705081) (lf 8120705081)) (node (lf 17248821409) (lf 9445804897225986129928) (lf 17248821409) (lf 17248821409)) (lf 70927023841345)) (node (node (lf 88253503491431971867082756) (lf 116558702215196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 9298023808194401697948) (lf 1112485874379390988) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15906726115) (lf 882793497424560142) (lf 15906726115) (lf 15906726115)) (lf 3277083)))) (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 6912548903) (lf 94569274638376) (lf 6912548903) (lf 6912548903)) (node (lf 17114325179) (lf 846775145766289422) (lf 17114325179) (lf 17114325179)) (node (lf 132507057873069) (lf 8707709957593427836942) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 95118293049477) (lf 3260781) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 139653278580836) (lf 97318390243469) (lf 97318390243469)) (node (lf 647183) (lf 999897535378866224) (lf 647183) (lf 647183)) (node (lf 111830139851395718072385586) (lf 8707863089876363362336) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1269787) (lf 878300893853155356) (lf 1269787) (lf 1269787)) (node (lf 483379) (lf 1144024267790204968) (lf 483379) (lf 483379)) (node (lf 8389402715) (lf 5903651732698609958920) (lf 8389402715) (lf 8389402715)) (lf 16846119099)) (node (node (lf 8191210140627843072142) (lf 139651400097918) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12685107355) (lf 9150593983432754987092) (lf 12685107355) (lf 12685107355)) (node (lf 15906676933) (lf 6936696424625011425292) (lf 15906676933) (lf 15906676933)) (lf 141304358969569))) (node (node (node (lf 2483101701) (lf 3440955) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824421) (lf 131952938975276) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691323553) (lf 1112477079225761818) (lf 106115691323553) (lf 106115691323553)) (node (lf 61030076833839) (lf 882793498229866522) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 113261375897743) (lf 3375481) (lf 113261375897743) (lf 113261375897743)) (node (lf 61027123585039) (lf 1117002668952191000) (lf 61027123585039) (lf 61027123585039)) (node (lf 16107962568) (lf 1153024870713393212) (lf 16107962568) (lf 16107962568)) (node (lf 8389599349) (lf 1062957275205697572) (lf 8389599349) (lf 8389599349))) (node (node (lf 1286173) (lf 1135014319756378152) (lf 1286173) (lf 1286173)) (node (lf 16443220149) (lf 9298239971626505338924) (lf 16443220149) (lf 16443220149)) (node (lf 105785658228184424664121374) (lf 9445453616455050592264) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664527037)) (node (node (lf 123705863954585) (lf 1135030264486920288) (lf 123705863954585) (lf 123705863954585)) (node (lf 68723839311925) (lf 1112473779482869768) (lf 68723839311925) (lf 68723839311925)) (node (lf 16711999717) (lf 8707655913298387664908) (lf 16711999717) (lf 16711999717)) (lf 9482761497348356702400))) (node (node (node (lf 73735) (lf 3195211) (lf 73735) (lf 73735)) (node (lf 15772016813) (lf 105565196386356) (lf 15772016813) (lf 15772016813)) (node (lf 9445602264933327044768) (lf 846775146974248992) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9372026984762365821102) (lf 8781496940485470027802) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954862087519273106) (lf 3178881) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 8781505959783715618958) (lf 1135017067730141212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 712787) (lf 1071978764487606323) (lf 712787) (lf 712787)) (node (lf 16980549813) (lf 1153029268558577712) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805813389) (lf 963877534721294388) (lf 10805813389) (lf 10805813389)) (node (lf 2023615) (lf 9150449850652492824628) (lf 2023615) (lf 2023615)) (node (lf 8657838175) (lf 8707709954294892953608) (lf 8657838175) (lf 8657838175)) (lf 141304358756543)) (node (node (lf 1351843) (lf 98966247473176) (lf 1351843) (lf 1351843)) (node (lf 139100906021021) (lf 1112519958971924488) (lf 139100906021021) (lf 139100906021021)) (node (lf 1117024664420122824) (lf 9445795892225754628108) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3244301))) (node (node (node (lf 1188972293469052932) (lf 3277151) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 59926672416781) (lf 14362935382) (lf 59926672416781) (lf 59926672416781)) (node (lf 13490495625) (lf 1112485875990003748) (lf 13490495625) (lf 13490495625)) (node (lf 16175194289) (lf 9445471644047699640352) (lf 16175194289) (lf 16175194289))) (node (node (lf 14429708439) (lf 15302418532) (lf 14429708439) (lf 14429708439)) (node (lf 11216124835161333661736) (lf 6641611585233067819048) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967193) (lf 6936606350433440595976) (lf 8120967193) (lf 8120967193)) (node (lf 16712114361) (lf 9445804925813288452156) (lf 16712114361) (lf 16712114361))) (node (node (lf 105014166282395) (lf 1008913531800387648) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953526453) (lf 9150666030031676768320) (lf 12953526453) (lf 12953526453)) (node (lf 15504023779) (lf 882783601685544972) (lf 15504023779) (lf 15504023779)) (lf 70927023743041)) (node (node (lf 88255274414894044026257412) (lf 136349911810076) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4362592315) (lf 135802840514572) (lf 4362592315) (lf 4362592315)) (node (lf 16846282987) (lf 9445453619753585475598) (lf 16846282987) (lf 16846282987)) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 105564391079976) (lf 11342766215) (lf 11342766215)) (node (lf 1581121) (lf 135802840530958) (lf 1581121) (lf 1581121)) (node (lf 139104127590573) (lf 1062957273729302542) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11544002701) (lf 3211631) (lf 11544002701) (lf 11544002701)) (node (lf 103915460010125) (lf 139654083887216) (lf 103915460010125) (lf 103915460010125)) (node (lf 1827023) (lf 1071953475719815216) (lf 1827023) (lf 1827023)) (node (lf 2007251) (lf 9445795903220870905888) (lf 2007251) (lf 2007251))) (node (node (lf 85232590831888008332066826) (lf 1116999920441557020) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1532083) (lf 9298275998224501112872) (lf 1532083) (lf 1532083)) (node (lf 1567320846489042972) (lf 882790198486974472) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 8389615725)) (node (node (lf 35736342732825) (lf 1080980471888609364) (lf 35736342732825) (lf 35736342732825)) (node (lf 16845856923) (lf 9298240000213807661152) (lf 16845856923) (lf 16845856923)) (node (lf 15369543845) (lf 8781370831999322030092) (lf 15369543845) (lf 15369543845)) (lf 141304358772929))) (node (node (node (lf 11074084997) (lf 3350935) (lf 11074084997) (lf 11074084997)) (node (lf 101716705222821) (lf 98967723868206) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557171361) (lf 135802840629274) (lf 106115557171361) (lf 106115557171361)) (node (lf 110621361578709332567638062) (lf 9445453626350655242266) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1237139) (lf 3473785) (lf 1237139) (lf 1237139)) (node (lf 16040468655) (lf 9150539907251877609496) (lf 16040468655) (lf 16040468655)) (node (lf 14295916691) (lf 135804585803870) (lf 14295916691) (lf 14295916691)) (node (lf 8389566565) (lf 8781650068370359042084) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946378253) (lf 1008913530458210348) (lf 1946378253) (lf 1946378253)) (node (lf 516135) (lf 9150395804158429397038) (lf 516135) (lf 516135)) (node (lf 123710025195679) (lf 8191093033839028895752) (lf 123710025195679) (lf 123710025195679)) (lf 1153060609606910140)) (node (node (lf 123708011454621) (lf 1135032463510175844) (lf 123708011454621) (lf 123708011454621)) (node (lf 95509714830349899919622172) (lf 806241099449761800) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 16711999657) (lf 8191201122429109239820) (lf 16711999657) (lf 16711999657)) (lf 3326211))) (node (node (node (lf 9597689991) (lf 3342667) (lf 9597689991) (lf 9597689991)) (node (lf 15772115119) (lf 13423296570) (lf 15772115119) (lf 15772115119)) (node (lf 1859779) (lf 107762877915168) (lf 1859779) (lf 1859779)) (node (lf 62129856946225) (lf 1071964473789366298) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2080579607) (lf 13087506460) (lf 2080579607) (lf 2080579607)) (node (lf 62125695688749) (lf 9298167905236374257692) (lf 62125695688749) (lf 62125695688749)) (node (lf 1108007568553951382) (lf 1153057309192093790) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9298276040562678857908) (lf 8781713125362212110384) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 846764701413228684) (lf 1116999922052169780) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 9076653869361316282518) (lf 8265105214304626065460) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 70925010329633) (lf 1062957273326649352) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099734106302)) (node (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 106115557073053) (lf 1112467182681440268) (lf 106115557073053) (lf 106115557073053)) (node (lf 1117024664419893416) (lf 6493947546356924235790) (lf 1117024664419893416) (lf 1117024664419893416)) (lf 3162383))) (node (node (node (lf 900812293645844612) (lf 3514795) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59927477723149) (lf 16913072252) (lf 59927477723149) (lf 59927477723149)) (node (lf 876635) (lf 999897534573559844) (lf 876635) (lf 876635)) (node (lf 1974509) (lf 8707655924293503942688) (lf 1974509) (lf 1974509))) (node (node (lf 18143619768329) (lf 16913031292) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030849705) (lf 6862999535715749363752) (lf 132503030849705) (lf 132503030849705)) (node (lf 1794139) (lf 8781280757807751200776) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 1071986466840494188) (lf 8523849851) (lf 8523849851))) (node (node (lf 122606352326799) (lf 1116999922857476160) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953526441) (lf 9372081002112122585152) (lf 12953526441) (lf 12953526441)) (node (lf 59930162520101) (lf 9445372553860781031436) (lf 59930162520101) (lf 59930162520101)) (lf 70926889590849)) (node (node (lf 95119098552453) (lf 94568603549726) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228341807) (lf 1112518859728715788) (lf 4228341807) (lf 4228341807)) (node (lf 1941613) (lf 8191093037137563779086) (lf 1941613) (lf 1941613)) (lf 3277089)))) (node (node (node (node (lf 1335431) (lf 3359031) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 131952670539816) (lf 15503581351) (lf 15503581351)) (node (lf 70922862567457) (lf 1062947927880466446) (lf 70922862567457) (lf 70922862567457)) (node (lf 1135037413930598572) (lf 8781650056275731136526) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9961593097067773902854) (lf 3408241) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8707709976289488437388) (lf 6346382606463792283672) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972559) (lf 1153057306105086000) (lf 14966972559) (lf 14966972559)) (node (lf 2023635) (lf 8191147092427720228900) (lf 2023635) (lf 2023635))) (node (node (lf 120409073885339) (lf 1116999920575774750) (lf 120409073885339) (lf 120409073885339)) (node (lf 93091568025198314593337380) (lf 8265006130714777223212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701911) (lf 9445426594857286320136) (lf 69825498701911) (lf 69825498701911)) (lf 8389566573)) (node (node (lf 10625756950164884652056) (lf 1008923977362178134) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 35738222026797) (lf 9372081032898448162936) (lf 35738222026797) (lf 35738222026797)) (node (lf 134705543946405) (lf 882795696313630732) (lf 134705543946405) (lf 134705543946405)) (lf 141304224686305))) (node (node (node (lf 13221601413) (lf 3522881) (lf 13221601413) (lf 13221601413)) (node (lf 12416524453) (lf 117659421818926) (lf 12416524453) (lf 12416524453)) (node (lf 106115288670369) (lf 1112518860668239898) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203907735759) (lf 8707601877799440515098) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12147957907) (lf 3391869) (lf 12147957907) (lf 12147957907)) (node (lf 131403519221903) (lf 9298167903037351002136) (lf 131403519221903) (lf 131403519221903)) (node (lf 8043744303020015894674) (lf 135805525327980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852564533) (lf 882808892869279792) (lf 7852564533) (lf 7852564533))) (node (node (lf 4093911069) (lf 1135014320024813612) (lf 4093911069) (lf 4093911069)) (node (lf 1515687) (lf 9297996778346138517550) (lf 1515687) (lf 1515687)) (node (lf 140202699612319) (lf 6936768480020026228744) (lf 140202699612319) (lf 140202699612319)) (lf 70927023726687)) (node (node (lf 8265006124671624773784) (lf 1135033563021803622) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557187757) (lf 107764153122824) (lf 106115557187757) (lf 106115557187757)) (node (lf 16175112361) (lf 999906878811783180) (lf 16175112361) (lf 16175112361)) (lf 3178761))) (node (node (node (lf 11208351879) (lf 3195229) (lf 11208351879) (lf 11208351879)) (node (lf 128655344107682) (lf 13423345728) (lf 128655344107682) (lf 128655344107682)) (node (lf 1026930679425286276) (lf 1062947929088426016) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13577380161132323242032) (lf 8781713113267584204826) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 5838725143) (lf 13087653934) (lf 5838725143) (lf 5838725143)) (node (lf 35737416605737) (lf 9298275991627431346204) (lf 35737416605737) (lf 35737416605737)) (node (lf 8120885333) (lf 1112519965682810988) (lf 8120885333) (lf 8120885333)) (node (lf 974935) (lf 1062957276816310332) (lf 974935) (lf 974935))) (node (node (lf 18144022421519) (lf 109964250529850) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639449) (lf 963880283903017018) (lf 3825639449) (lf 3825639449)) (node (lf 8657838113) (lf 8781650052977196253192) (lf 8657838113) (lf 8657838113)) (lf 2105473)) (node (node (lf 55528357437477) (lf 86871887822876) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100905971885) (lf 1112477078286237708) (lf 139100905971885) (lf 139100905971885)) (node (lf 7315742819) (lf 8781343811501069385742) (lf 7315742819) (lf 7315742819)) (lf 3293455))) (node (node (node (lf 106507) (lf 3359079) (lf 106507) (lf 106507)) (node (lf 15906250925) (lf 126458199326806) (lf 15906250925) (lf 15906250925)) (node (lf 1925327) (lf 1071955128611618852) (lf 1925327) (lf 1925327)) (node (lf 16175177905) (lf 8191201133424225517600) (lf 16175177905) (lf 16175177905))) (node (node (lf 10805780631) (lf 878300893584719896) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607917) (lf 9297996775047603634216) (lf 132504104607917) (lf 132504104607917)) (node (lf 745499) (lf 6051171642093026263048) (lf 745499) (lf 745499)) (node (lf 17114833147) (lf 9445795937305731367006) (lf 17114833147) (lf 17114833147))) (node (node (lf 122606218076303) (lf 117661166649355) (lf 122606218076303) (lf 122606218076303)) (node (lf 16711622825) (lf 1144031966519083094) (lf 16711622825) (lf 16711622825)) (node (lf 1603340847750594596) (lf 6936669403027247153164) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 70926621089889)) (node (node (lf 125906229502117) (lf 105563719991326) (lf 125906229502117) (lf 125906229502117)) (node (lf 8523341871) (lf 1153019920293822476) (lf 8523341871) (lf 8523341871)) (node (lf 62129722662957) (lf 6936768483318561112078) (lf 62129722662957) (lf 62129722662957)) (lf 3309861))))) (node (node (node (node (node (lf 286725) (lf 3522857) (lf 286725) (lf 286725)) (node (lf 8412526040113556504708) (lf 136350046027806) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114341567) (lf 1112479277443743758) (lf 17114341567) (lf 17114341567)) (node (lf 13429788193594314407980) (lf 9445525677347623534606) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206988890263601156) (lf 3178861) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 15906349229) (lf 138553498501216) (lf 15906349229) (lf 15906349229)) (node (lf 1695823) (lf 107764153450544) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 1062957274937262112) (lf 1007733) (lf 1007733))) (node (node (lf 12416393353) (lf 1026927927625547800) (lf 12416393353) (lf 12416393353)) (node (lf 1080969475564863656) (lf 963880282695057448) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14698569883) (lf 8707502788712033533960) (lf 14698569883) (lf 14698569883)) (lf 17114816731)) (node (node (lf 8191075032088930599054) (lf 131954818703472) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12819341499) (lf 1144046260170244208) (lf 12819341499) (lf 12819341499)) (node (lf 130307497681061) (lf 9445426597056309575692) (lf 130307497681061) (lf 130307497681061)) (lf 141304359002361))) (node (node (node (lf 873787397950718084) (lf 3522871) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 31338833158153) (lf 105564659515436) (lf 31338833158153) (lf 31338833158153)) (node (lf 96718788228421268288241696) (lf 1153019920428040206) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129856897071) (lf 6051252716781923729434) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 95668115988614) (lf 3391859) (lf 95668115988614) (lf 95668115988614)) (node (lf 61027123601455) (lf 963880281621315608) (lf 61027123601455) (lf 61027123601455)) (node (lf 15034073288) (lf 1071960072789655603) (lf 15034073288) (lf 15034073288)) (node (lf 1728691) (lf 8707709969688055742500) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952629915) (lf 963877533915988008) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12416622757) (lf 8855446056262632734764) (lf 12416622757) (lf 12416622757)) (node (lf 105785658228184424664186958) (lf 8191075019440519381000) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 139105067180221)) (node (node (lf 106113677910173) (lf 1144031961552699403) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570860061) (lf 806222407751811080) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040911075) (lf 6936768482219049484300) (lf 16040911075) (lf 16040911075)) (lf 9482770506747171700928))) (node (node (node (lf 1006706695) (lf 3260743) (lf 1006706695) (lf 1006706695)) (node (lf 6789194545579406164104) (lf 136351119769646) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595545776) (lf 1112479278651703328) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9372026984762366017742) (lf 8781442897289941483546) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 14295670941) (lf 3441023) (lf 14295670941) (lf 14295670941)) (node (lf 16040452239) (lf 9150359765465805717532) (lf 16040452239) (lf 16040452239)) (node (lf 16443416773) (lf 140750643159168) (lf 16443416773) (lf 16443416773)) (node (lf 16712114357) (lf 999906881227702320) (lf 16712114357) (lf 16712114357))) (node (node (lf 10537361549) (lf 1144021519413788718) (lf 10537361549) (lf 10537361549)) (node (lf 1466519) (lf 9298276001523035996206) (lf 1466519) (lf 1466519)) (node (lf 9371950412022486253726) (lf 9445525674049088651272) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304358985951)) (node (node (lf 2617548835) (lf 1144050657881211000) (lf 2617548835) (lf 2617548835)) (node (lf 139100906021045) (lf 1112518859460280328) (lf 139100906021045) (lf 139100906021045)) (node (lf 16712081577) (lf 8781650055176219508748) (lf 16712081577) (lf 16712081577)) (lf 3326217))) (node (node (node (lf 1188972292462395396) (lf 3162463) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 59926672416805) (lf 136352327729216) (lf 59926672416805) (lf 59926672416805)) (node (lf 1468229559387799558) (lf 1153019921635999776) (lf 1468229559387799558) (lf 1468229559387799558)) (node (lf 16175194349) (lf 8191093047033168429088) (lf 16175194349) (lf 16175194349))) (node (node (lf 10671546515) (lf 14228676692) (lf 10671546515) (lf 10671546515)) (node (lf 11216124826914795126824) (lf 8855401012569777553438) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967253) (lf 5903588682303826657288) (lf 8120967253) (lf 8120967253)) (node (lf 2039929) (lf 9445732868219250393148) (lf 2039929) (lf 2039929))) (node (node (lf 86441664369572614550765582) (lf 109964250579008) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 3825541145) (lf 8855401031261475225664) (lf 3825541145) (lf 3825541145)) (node (lf 140752589668512) (lf 5903597691702104670220) (lf 140752589668512) (lf 140752589668512)) (lf 70927023808625)) (node (node (lf 88255274414894044227608610) (lf 117658213859356) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 9298023808194401632412) (lf 846775145632071692) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16846266603) (lf 8191075022739054264334) (lf 16846266603) (lf 16846266603)) (lf 3293467)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 6912598055) (lf 95668786282536) (lf 6912598055) (lf 6912598055)) (node (lf 12819226783) (lf 107761669398542) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091621) (lf 8781496933888400261134) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 94568470126724) (lf 3309933) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304007577765) (lf 136354877866086) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 1112511165563125808) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 8781650066171335786528) (lf 2023669) (lf 2023669))) (node (node (lf 32437673631771) (lf 878307490923020316) (lf 32437673631771) (lf 32437673631771)) (node (lf 417827) (lf 9150593959243499175976) (lf 417827) (lf 417827)) (node (lf 8389402709) (lf 6051225685288554807304) (lf 8389402709) (lf 8389402709)) (lf 9372081034554964132026)) (node (node (lf 8191210140077751713934) (lf 963886881576763476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845873339) (lf 9150593984532266614870) (lf 16845873339) (lf 16845873339)) (node (lf 15906676901) (lf 882793497290342412) (lf 15906676901) (lf 15906676901)) (lf 141304358969537))) (node (node (node (lf 2483134469) (lf 3522875) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 136350985551916) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 806241100657721370) (lf 141300197744817) (lf 141300197744817)) (node (lf 69826438324271) (lf 8191075029336124031002) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 927837191354310790) (lf 3408249) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11879702695) (lf 1135017067461705752) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1153024867290767420) (lf 5839167571) (lf 5839167571)) (node (lf 8121131109) (lf 1071964474460454948) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236557) (lf 1144021519011135528) (lf 18143888236557) (lf 18143888236557)) (node (lf 16443154597) (lf 9372026947921477763116) (lf 16443154597) (lf 16443154597)) (node (lf 105785658228184424395685918) (lf 6493992579054663139336) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153060609606975724)) (node (node (lf 123708011454623) (lf 1144037463741677664) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311917) (lf 806232303356608520) (lf 68723839311917) (lf 68723839311917)) (node (lf 15504023753) (lf 8781442889593360089100) (lf 15504023753) (lf 15504023753)) (lf 3162371))) (node (node (node (lf 1543626759) (lf 3244363) (lf 1543626759) (lf 1543626759)) (node (lf 12550774947) (lf 131953475846196) (lf 12550774947) (lf 12550774947)) (node (lf 9445602263833815416992) (lf 1112492472791433248) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9372026984762097385646) (lf 9445579727140221845530) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954862087250788484) (lf 3211649) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1450033) (lf 8855401011470265925660) (lf 1450033) (lf 1450033)) (node (lf 778327) (lf 1071978769118249054) (lf 778327) (lf 778327)) (node (lf 16443547861) (lf 8707863098672456384560) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684894365) (lf 1026927929504596020) (lf 12684894365) (lf 12684894365)) (node (lf 1368215) (lf 9371810779537410097204) (lf 1368215) (lf 1368215)) (node (lf 6510338081) (lf 8781496930589865377800) (lf 6510338081) (lf 6510338081)) (lf 140204578824415)) (node (node (lf 15235063971) (lf 105563317338136) (lf 15235063971) (lf 15235063971)) (node (lf 106115557138605) (lf 1153019920025387016) (lf 106115557138605) (lf 106115557138605)) (node (lf 1117024664420122792) (lf 9445804899425009385484) (lf 1117024664420122792) (lf 1117024664420122792)) (lf 3260685))) (node (node (node (lf 110512261111943) (lf 3293535) (lf 110512261111943) (lf 110512261111943)) (node (lf 33538124849165) (lf 15034024032) (lf 33538124849165) (lf 33538124849165)) (node (lf 1646729) (lf 846775147242684452) (lf 1646729) (lf 1646729)) (node (lf 17248952559) (lf 6936768493214165762080) (lf 17248952559) (lf 17248952559))) (node (node (lf 14429642887) (lf 15436636262) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783085) (lf 7084333443002902364200) (lf 106114751783085) (lf 106114751783085)) (node (lf 1549291054145634328) (lf 882782501905465352) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 17249018041) (lf 1062971571004342366) (lf 17249018041) (lf 17249018041))) (node (node (lf 122606352326811) (lf 1026927930309902400) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416622761) (lf 9298239982621621616704) (lf 12416622761) (lf 12416622761)) (node (lf 15369789603) (lf 8190993956846249820172) (lf 15369789603) (lf 15369789603)) (lf 70927023611969)) (node (node (lf 88255274414894044227608580) (lf 138548935098396) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4362592303) (lf 999897532962947084) (lf 4362592303) (lf 4362592303)) (node (lf 1958123) (lf 6493992582353198022670) (lf 1958123) (lf 1958123)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3424565) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 13423149096) (lf 15503532199) (lf 15503532199)) (node (lf 35738356162593) (lf 999877188910473230) (lf 35738356162593) (lf 35738356162593)) (node (lf 1135039063399416036) (lf 1071964472984059918) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 94568470126724) (lf 3260783) (lf 94568470126724) (lf 94568470126724)) (node (lf 130304812884133) (lf 138555109113976) (lf 130304812884133) (lf 130304812884133)) (node (lf 1958095) (lf 1071955129416925232) (lf 1958095) (lf 1958095)) (node (lf 2007219) (lf 9445804910420125663264) (lf 2007219) (lf 2007219))) (node (node (lf 85232590957989897477251082) (lf 1135014318951071772) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466531) (lf 9372062974519473537064) (lf 1466531) (lf 1466531)) (node (lf 1567320846086340636) (lf 8191047997842755108872) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 8658067565)) (node (node (lf 53330676293661) (lf 1117009268907638868) (lf 53330676293661) (lf 53330676293661)) (node (lf 9224227824150620029082) (lf 9298276037806919712880) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134706081079493) (lf 9445453618654073847820) (lf 134706081079493) (lf 134706081079493)) (lf 141304224751857))) (node (node (node (lf 13221568645) (lf 3375425) (lf 13221568645) (lf 13221568645)) (node (lf 97318121808009) (lf 102266258800686) (lf 97318121808009) (lf 97318121808009)) (node (lf 106115557105825) (lf 999897533902471194) (lf 106115557105825) (lf 106115557105825)) (node (lf 140203907735787) (lf 6493992588950267789338) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1269907) (lf 3539321) (lf 1269907) (lf 1269907)) (node (lf 97318524477583) (lf 8265105198911463276568) (lf 97318524477583) (lf 97318524477583)) (node (lf 14698602707) (lf 129755526299699) (lf 14698602707) (lf 14698602707)) (node (lf 8389566549) (lf 9445732855025110859812) (lf 8389566549) (lf 8389566549))) (node (node (lf 4093878299) (lf 1026927928967725100) (lf 4093878299) (lf 4093878299)) (node (lf 93696104730989123072213014) (lf 9297969756748374245422) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862871) (lf 8707601867903835865096) (lf 140202833862871) (lf 140202833862871)) (lf 1139548161054703804)) (node (node (lf 123708011454617) (lf 1144039662764933220) (lf 123708011454617) (lf 123708011454617)) (node (lf 95509714816837451367415836) (lf 1112485874110955528) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15503794345) (lf 8707709956493916209164) (lf 15503794345) (lf 15503794345)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 3178841) (lf 10134560903) (lf 10134560903)) (node (lf 102266259734690) (lf 123157785346106) (lf 102266259734690) (lf 102266259734690)) (node (lf 125908377215173) (lf 135802840678432) (lf 125908377215173) (lf 125908377215173)) (node (lf 70926084202545) (lf 1153029267082182682) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 5838675991) (lf 13087522846) (lf 5838675991) (lf 5838675991)) (node (lf 35737416622121) (lf 9371954881531346681884) (lf 35737416622121) (lf 35737416622121)) (node (lf 135254360342678) (lf 1071986461069115443) (lf 135254360342678) (lf 135254360342678)) (node (lf 991351) (lf 9445795912016963928112) (lf 991351) (lf 991351))) (node (node (lf 1302559) (lf 1135014320561684532) (lf 1302559) (lf 1302559)) (node (lf 1515577) (lf 9298167918430513791028) (lf 1515577) (lf 1515577)) (node (lf 1056865) (lf 1071964472581406728) (lf 1056865) (lf 1056865)) (lf 9445881521099733975230)) (node (node (lf 29139809902627) (lf 126454038577176) (lf 29139809902627) (lf 29139809902627)) (node (lf 139101174472877) (lf 806229005090111500) (lf 139101174472877) (lf 139101174472877)) (node (lf 1117024664285675688) (lf 6936669404126758780942) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3211535))) (node (node (node (lf 7379454317793297612932) (lf 3391845) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879686309) (lf 17047289982) (lf 11879686309) (lf 11879686309)) (node (lf 1486246157188972554) (lf 1062947929356861476) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 16175177905) (lf 8781442900588476366880) (lf 16175177905) (lf 16175177905))) (node (node (lf 1677910025) (lf 17047249022) (lf 1677910025) (lf 1677910025)) (node (lf 132504104607919) (lf 7084360464600666636328) (lf 132504104607919) (lf 132504104607919)) (node (lf 778331) (lf 9445363544462503018504) (lf 778331) (lf 778331)) (node (lf 8389615723) (lf 1153051260133310572) (lf 8389615723) (lf 8389615723))) (node (node (lf 122608365609119) (lf 1135014321366990912) (lf 122608365609119) (lf 122608365609119)) (node (lf 12953526425) (lf 1008923977697722454) (lf 12953526425) (lf 12953526425)) (node (lf 64328745918501) (lf 5903651734897633214476) (lf 64328745918501) (lf 64328745918501)) (lf 70926889525345)) (node (node (lf 125905692598437) (lf 95668115193886) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341791) (lf 1071933684510515212) (lf 4228341791) (lf 4228341791)) (node (lf 68727060930667) (lf 8707601871202370748430) (lf 68727060930667) (lf 68727060930667)) (lf 3326241)))) (node (node (node (node (lf 1597575) (lf 3408183) (lf 1597575) (lf 1597575)) (node (lf 1384489) (lf 136350717116456) (lf 1384489) (lf 1384489)) (node (lf 35737953509409) (lf 1112518859862933518) (lf 35737953509409) (lf 35737953509409)) (node (lf 1135039063399366828) (lf 9445732842930482954254) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9961593105863866925062) (lf 3441009) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1433647) (lf 7822194189957278826520) (lf 1433647) (lf 1433647)) (node (lf 16040714383) (lf 107764757454908) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 8707655926492527198244) (lf 2056419) (lf 2056419))) (node (node (lf 102815008776339) (lf 1135014319085289502) (lf 102815008776339) (lf 102815008776339)) (node (lf 11363716799950966136882) (lf 963880282963492908) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 53332690001951) (lf 6051252706886319079432) (lf 53332690001951) (lf 53332690001951)) (lf 8389566525)) (node (node (lf 10625756967207516225564) (lf 1026938375871692886) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026781) (lf 98418102820912) (lf 35738222026781) (lf 35738222026781)) (node (lf 9003074083391570215076) (lf 8191093036038052151308) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 141304224555201))) (node (node (node (lf 1351813) (lf 3547567) (lf 1351813) (lf 1351813)) (node (lf 11342749833) (lf 123156980039726) (lf 11342749833) (lf 11342749833)) (node (lf 141300197695665) (lf 1071941381091909658) (lf 141300197695665) (lf 141300197695665)) (node (lf 140203907735727) (lf 6936768489915630878746) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10537345157) (lf 3416479) (lf 10537345157) (lf 10537345157)) (node (lf 11745419407) (lf 9298239960631389061144) (lf 11745419407) (lf 11745419407)) (node (lf 1744981) (lf 130855037943859) (lf 1744981) (lf 1744981)) (node (lf 7852433461) (lf 8191201142220318539824) (lf 7852433461) (lf 7852433461))) (node (node (lf 4093878285) (lf 1144021519279570988) (lf 4093878285) (lf 4093878285)) (node (lf 1515671) (lf 8486367060699206123566) (lf 1515671) (lf 1515671)) (node (lf 8265145767599913156766) (lf 882802293115060232) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 115457138711704186634747966)) (node (node (lf 1008911880453079196) (lf 1117024662070427760) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 106115557187741) (lf 135802840481800) (lf 106115557187741) (lf 106115557187741)) (node (lf 16711983305) (lf 1062957273595084812) (lf 16711983305) (lf 16711983305)) (lf 3211529))) (node (node (node (lf 747680011046158471) (lf 3244381) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 128655344124066) (lf 117660629778496) (lf 128655344124066) (lf 128655344124066)) (node (lf 1026937276495052932) (lf 1112518861070893088) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1657395039200722992) (lf 9445804907121590779930) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 10268893331) (lf 13087703092) (lf 10268893331) (lf 10268893331)) (node (lf 62125695672361) (lf 9372062967922403770396) (lf 62125695672361) (lf 62125695672361)) (node (lf 5839167513) (lf 1153051258992459884) (lf 5839167513) (lf 5839167513)) (node (lf 2040055) (lf 1071964476071067708) (lf 2040055) (lf 2040055))) (node (node (lf 52229017165839) (lf 1080971125435793466) (lf 52229017165839) (lf 52229017165839)) (node (lf 8120639541) (lf 1080973874617516096) (lf 8120639541) (lf 8120639541)) (node (lf 17248821471) (lf 9445732839631948070920) (lf 17248821471) (lf 17248821471)) (lf 70927023841401)) (node (node (lf 29139809902597) (lf 92369446043676) (lf 29139809902597) (lf 29139809902597)) (node (lf 139100905906333) (lf 806234502648332300) (lf 139100905906333) (lf 139100905906333)) (node (lf 8255283307) (lf 6051252710184853962766) (lf 8255283307) (lf 8255283307)) (lf 3326223))) (node (node (node (lf 122891) (lf 3408231) (lf 122891) (lf 122891)) (node (lf 12684992677) (lf 139652339056726) (lf 12684992677) (lf 12684992677)) (node (lf 1794243) (lf 1153019921904435236) (lf 1794243) (lf 1794243)) (node (lf 2105585) (lf 8707709967489032486944) (lf 2105585) (lf 2105585))) (node (node (lf 10268893321) (lf 109964250251288) (lf 10268893321) (lf 10268893321)) (node (lf 864788446912544936) (lf 8486367057400671240232) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 6376087579) (lf 6493893499862860808200) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 9445804944504986124382) (lf 16980599019) (lf 16980599019))) (node (node (lf 122608365592731) (lf 117661167542358) (lf 122608365592731) (lf 122608365592731)) (node (lf 16711622809) (lf 1117015866312949856) (lf 16711622809) (lf 16711622809)) (node (lf 1603345246266892324) (lf 882790198755409932) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 70926621089857)) (node (node (lf 6641602578041397330052) (lf 13423067166) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523341855) (lf 1153057303689166860) (lf 8523341855) (lf 8523341855)) (node (lf 68727060930605) (lf 882802293517713422) (lf 68727060930605) (lf 68727060930605)) (lf 3375401))))))
set_option maxRecDepth 524288 in
private def p31243 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x209a80cc7a920321eaa3f1c8bb0fc51fd682287f4a03f17c480f508780ba0afc05750858a2a3e260d1885d9f122172841c5d70baa15b42d5445b88a2116a6bed0831b1a04cc6be5083827604d471550818f7e41fe45d87caa0fb108483dc71714d141e68218a60a0ef1144021845ca0eb1c5c7704f09862a3c22839c4e90a2d2c663838756962b1c843034b11962a2c443b48b18a0e33d7c174506f85860d52836c7bf00c941ae372805b09b10e5e18a840b072d41a6026802b20ad419e09e813f026e35da832c71b14d1418e3908a689f73157c7dc506194d629843b48a66a0bf156c28a505d862a0e5a82dc2c70bde096226bc6e509ad416620c82e8a0af1f2c45d87bf20ab03e40325053839a0972440c8b31101204641a8810a0a306fc0dd8377088d413e19381fea09b12c435448a7914e1a32825c039028e02dc0685025815e006c0954875858e17bc81247ed90ea1fb2824d0310d51411e2b98604a08b22643e1445f88a2117a821ca6509462972820c0f900d540fe0ad85531fcb03e40ce47c182fa3f92036c8ab0f8201ae036800100d540f6234902ca0770d2c222480d85da1f04455880ca06f114481b4f6b81c23daa81cc7cf1fee068a81bc04108bd40d633584a4a0670734102503188aa17c4242502f8be617c4354502d8cfe12923f0c7e111721fba815c2c71fe51fde41a87f69f471b947d150298bda17ac35450278832067a812c25f003a02ba811c5030bda1212810c505024d407e0e9825ea03b00d4084823b00f5406e337874b0c99406636087369ff300ec7fc501788aa1aa280ac1cd04ad404e0e681fe95fb050c0484af995fa0e6c57c501186ee1112807c54d0a2940362b28fb8a017040c0395009803a3f9a803c015025140161408f64a00700ec0e68feea003157c2554fff80aa3c327fec88d076a20c644c88308fa720d43e94ffb863603cc0644ff98502025a334c6690e8a19327fbc8990fe93f662f7825f1fb2096a7fac8bb10b93fce2f7864c9fe317bc2424fef850207fa7f6c2c70bde2a7a7f5c13d0a293fa602a80a89fcf17bc12f4fe5816e3f8e28281249fc300ac0434fdf857a02aa7eec02b00cd3f6e1c681268fcb22643f24fd9839a0a727ebc38f0e1d3f5613f8fd3839a080a7e8cfc7010d3f3e3908275027e181c78880889f9b181c7e5c88f10c510c6218844106a93f2618c8317004d3f1e78886069f8b08940f24fc3858e02aa407c871101d3f060b8817306a93efe10681f4911f21c4447454586f6042a2a0c54508f6150231ec47d090614fa31bc63d0c6e12127dec0e909a93e06370840d1f011d5e37087569f771bd436c87610c521cfa7dcc66f09551f563ea88b90f793ede09a8d8a90ab215423b4fb5880e111a7c9c8ab0f81230e7c988c2911322ec4444f398dbe3ce27c2cf85063d3ece1bf8f389f63101c3c9844c9f5f0cfc19d81849f5b20dc462c8c511853eae27f816102293ea61a5844c9f4f06d42254fa59e261f227d1c4b109ad3e861a781849183211445587d8907b20f441f88c0902f22cc40b4829918a20a240ac1351a191ede3db8815063d3e7e2c086a89f3b062c18f4f9b8d92183c3974f998d421cca7cbc4110c953c8611483371e421ffa40dc59304091ee63dc881a863f0c2c18f4f958dc21bf43a94f93918a22b2402c8a310093e4630987349f1f20ec458c8b311613e0e364873283173e0c4574187830e0d2c0c54f8d833a3e2e3e58f8991761fc27c3c6cd0e6522963dc883c8f771eec452868c9f0b20e47c1c8bf10293e063848756903b1eec40e8336900722cc401487d918a21f2450c8a31141108e41b84229eff1bf439782910e653df618a86e10e121aa2198c31306610fd61fa8f7b8df20e0e18683829ef31bf43aa4aa38bd22a7e0e682588e732a8c2738a9e8e6b1ce4348873497331b9407284b109a92e5e3658736889f0cdc79088368897113c19d844a96db2db45cb876517313dde0b78f75816e04927b9c03d01213dc60a68f6c9edf030c7b6c039012105de085817706a93dae1bb81ab02153da621f842f06a93d9e14c8f658076024a55dc349088d2ae601e845c956f00f40494ab58d221a84264428d851a024a559cab3156a2ae426d8aba95672ac455b84dd15652ac627084e715613d8e0178265010e3d861738f5f8f9622ec4054f5d856a192a7adc7cf10c322644304f598d921aa27abc5e909093d562f184849ea70a2430c4f518cfa12aa3fec8710ff93d3e28086a89e9b0e240b681229e97199c2f186189e93014c7a3c2a9013d3d1624c84a89e8714142424f0f805e3c3c0434f41892e19ac2544f3f8e421822043c07d010d3cf600b8f329e7719d430c4f398d821bc279bc0171e6b0a24049409f80fe027a799c27b01253cc615980aa9e5f007400b8f2d848601d2795c37708993ca645f88a6908322e44204f2780ce1fe445d87be9e4b19543024f23866e204c790c8c510393c7e029809e9e3b199c78dc497095102fe20986fd017d3c6614786189e2f1f2478ac8b90fa9040608083549e2722e43f04f11911e21c43e84f0f83d21f343fdc8ab0ff53c3624c80aa9e1711f425340bf8dc214ec3c58756817702ec05f80269e13103438483969e0f1b84321821d843a16aa782c56b0af53c0e120823106a907d62b585a483e312040f881f5004d2a961ac83631549) (ReplayFast.packedGroup 6 0x1c242068754a3231054182518f881604a28c6cfcb21e90a4e1498092a317099c792518990a6211a227c44f0849461e2848507230b16142cb86a8a307218423b5181a1ea453c8bfc7df10c945f62f98484a2f7056424980a10c66226c3ee517989b6118a8bbc1591f7145d60239154a2e716541025171899e14a2076c0ed09b13c962ed8f24a2df01547984245846609128afc4fd22be153c78990c2a2db123c411516b825e13fc0ad852910d221ac3f18845022a002423142b781520adc0555119839a4462837c2bf20dd45a626f819ca2cf06040c18354856f103c15b44b98972135a87ac54f21e9459605b8128a2c7458479450c59e52013424490c4a2c31efc83f8feea2bf056c27f8114a2bb016c02e83548bcb179424247e189fa056408a87e10339456e27e815921ae04528acc1071e41455e8408f28a2ab057c2a9914f22a706748a8cff70fb5453e248815f01394536029848d02b204bc8a5c09d1e2e0212852c1cd21493d0e2f18f42a29303e455851478bde3d0a8a2c25904ba084c20482cca287153428851418512025a3eac7d500cd44fe13280868ae3074c2b8511f8d8e447a89ec58d215944d689a8f1ea2770abc12c513989220584050513781921b4c06543978e060e5a7e1c49f1f8544d63eb907f010d17962f385e50d5144ce232829f0b42192a42fc84510bd44c6163825ea25f212c434512d88a21212895c509072a04a2894c49111a1449e13e8618a24b1634891c04108b9448685e87d500c5447e1b986f0a23b166c83b511b84ca442611291092121034e23288c11e3d03360698015019944661418202a22f099488ac2251fc242047ee51138bd209f412c511184c2021a887c5070d5144368408086a21705ac85c5109a1023f82870c5e904fa4382883c5e90c31441678b8f1ea2070a4c55b5101808e019a87fc225212143f637e875aa1f71034384875a9f3f162c7cf50f988fa186287bc0a900b60d5285ec49321791fa642a87e9022943d627b85128203042408050cf89ee433a879c7d3010943c63e48084a1df19dc2c78618a1db030c22d50eb88124172874c52921cf21b442350e5908641fc04250e38d961cca870c6770b1a186286fc70d072d43761aa90db81ce03ac01350d99e2a027286bc7e50fb6027286ac7170cb2182a869c01b00e5434613d90949e87126c7a150cf8a96144a866c4bf08bd432e38b86590c0d4326016822500cd431e06586d103fa0dc419850c5899e1ef44208462a187216c28950c19e4201c285fc27b156d023e01c808ea17b011c7a350bb8886070285cc1411ee942de1588354a16b0acc05650b389fa045a858c4c50d51232e3a18383105f20bc46550af88ea145245ec141117916762c4859d0d51429e3a587a8a05700fc853501b89ee212a806c4fd10453fbe01580849e073c0c1824fbf85660c127dcc04701393eae1368fe081fb03f408283549563011c03248d1808e027a45fc47d04b122f605b80ca9177014c45cc4cf08c522ce1548f1e907f058441f88ab8012027231ac5db055218d2454c05308c5229e02387c91e2a027a43ac49f10e90d9e0158366914700ec7f7417781c205da44cc4972019224e24d8fb88cd317b433448858936406a41fc0811f551d0636d8fbe8dd313b455841f58db607d22d2c6db0b490e1618683848daf1b5c37446d98db21d023a1c6d90e851cfe36c873e8233020408c41178102045a08ac0810229028603f80a0863b0c2c18e432186160c8204dc07f0135028e03f80a2813b01fc04e408580fa0212044c07d0111022e03e808a906b127c815482f907e20ba403c83f100d1a36459868c903f22cc40f47b5906a1ed23f4c8350fd11f7e41a87de909722ec4254011917600423fcc8bb0ff1178645185e090f3228c43c4877917e229a438c8bf1179219e45f8876905722fc415485990e22342419c8711065214e44c88588f6722ac3d9484591562112411c8b910451ebe45c87ae90a322e4449484f9172219a346c8a90d19178644285e088ef214423b484d909e11da425c84d08ed209642984769047212c23b4337904a0cda410c823066d207e41083368f63207c19b40118f6200423dac7b500211ece3d980108f5f1ebc0084f1f891a01fc78f50ad806e11727d9c6df1f653eee1fe8fba9f7b12e47de4f798dc23de23a9c6e10ea52a961b28aa48eb71b843ad47558dc21d5225ec45309791d6637087588de31b7c378421d8dc608722d5c6e30b5515c622a857088b3114422c445d88a21172269c6e509a5135637284d489b31b9426c42c9893e0b227f4c4991fd12a8e1418aa29573114455c48978c6a14b444b886d913221b2855c021049e04a2854c277153d429e1aa8105064e0322852c277040541b604387cb8f9622ec83650a382d20d522b7c56f004d4286267847708c6213445d8842856f0adc1aa489b90e2226a84fc5830b221aa284ec73d0c693f7e24f8fdea1371c0c12e4f2180ae3c82216c42d05760c12790c05906a90d9e7ee806506ce3c8284cc0310121425e26f80648f8f20d43e3407b848601e603c801300f542562f782b504b1424e3908514a12301347ee508f81f215640d14f29809a4152104c3370d1a3ca440f42018412005c10042c980ba0b24055508d86ee0322845c4b30a15422639a8a68a08b3f2c3044245848a0d52413c337107e)) (q (ReplayFast.packedGroup 6 0x1f6c7fb86831d920564950855b0cfe3bda965d1b705cd4b260a98f6ca58300e43418ec90f8a385433780971dea0aa496052c780760a5404952c58832423a3e2d0050f894a9620d92a4a5873e4c82047c59ee2065c7568499094e00e42a484990d063b24743809101264b0c3e287c3101e3fdc96091cb257d4b0e743802d1e51286e2b084a6832f4b0c2e485bb1d5a065c6df86831d9200b41128651227e3d8c3e6829f1f26019c02280471e1a38520cbc6831d9208947b88e8714364b1403587c5101e4b1c50a8419032e3b740a989dea58f1a0c7648651082a0bb4130826303c6025476e83d114214b0e2e492c31d594b1607c8e86a5871a0c7648225094628623dbc7b10d7a1eda960c6831d92194413092bd05ce089475652bf825a409c0a98edca57b1a0c764865104c20a5482c8edca5770e4c12b50659dba3bdc39a841d20c94ae62678a7a917f09ec45f50d9a1b2019295bc10300f14ad605b90b90a0e4ace89b84c901954ac613d92a8a55f00c479952ad90e61f7c04e526f82ae41fc93781b8a55700c404952a98072024a953c2a91ec20222952c71b07694a8e0ac819f0fe21fbc3f18f150142026c238800902294a8609e9026a53f00cc130826504d23ab476e81cd047e4a7619581fea5374a6c1308265153e3ab294dc087011200bc09f8ead1dba4a6613f8a9ea52f05243e041cb845e072c0ff5295826a0452949c3e307c21c44096851525233d6c044528f852e17a4939528d8b32161c3544897815202ac0ab829f112d4a2e39085db1f8d4a261eb8734a50f0e3412d48a9891a22a2942c67509514a0e1419052a267014c78a88412266027a45fc2b30126004c00b88bf01554a0614d8094a33f22ec029919f109149fe02684cf21d2118a93ec4fd0266045293dc13d0a9e13dc8495279806249de1428092a4eb04e404551cb82ae472a913c46d215922a64208f1500a622a404e84cb244d49ce0e6838d04b911960268464a4e309b4043526f825a0212936c02b22c704ec8b144318152070402d805d086149ae28a90f3a1e62192934c55f0cf21292911d2230115499e7d28084a4cb10cc11a8306a4c704ec930d2230111497e24a84d4965305f4095445f807a117a025c04b10392c8659484eb164149760e68206a06740cc14e42098ad6082292dc3770891496607284d6a4af0d2c19d810a90cf219c457525583ba07841dc49e593da279426e89e6a4a71254253506d808e41b2928c0210409493e24688a880db01b43e6524d82c23ee2925c26f0115492624c80a8a48f1b2c39752458a76104c3ac46e989aa1ba2921c04308bd48f65eb8bef02c22f4a5bdd23d16f549065bf8daca0db00ac836523f9e121932162c43b037d037e07180df004d0b0616082c506a948f61368b7ea47738547778e53107f3c4c78a8491107d199633291f4a47303a40135237899e2dda916d22d1b4d3a6613a82731d312dfe5bf8ec104de3a7a5bfc26904ca3a9a5bdd2351b6e2ab61318da09553103c2058fe6954f2a9c5bd8aa909c22ab25bdc4e509c62dfa553cb77154e13b45bd523584da099c1358d9aa32f1acc8cb52339162227a918c6e30dc2191a917c483012e005c12e522d84e236625c7c03f01912e3623f8b8b868e017c7e44b8985d246dc78f4ab39e2a3c7a374cab30dd22e2427184df17192e265c584e9171d1ba627586e909ca2e228d6c03f019a032c18991aca457125c33784a4a45309b432a8606a44f055c29f522591560452911cf5b0a2548860298464a43f0ba4405880920fe3c540438001013545ee154917aa43b04bc1368088a437120c090825ea4330e4c1ca875481d703ac0708072a42f126425352158e7a14b27e3cfc70115484e282816f0a7d18ae267807d219e152c27b885b1082213c41184670c56149a908c289241f17a412e520d82d602a2905c16b1fd1482608383250191481e010825ca40b01342314701816e0e340944219804e3f2410c83548dff1bfc380848487fb0ff439f52038026007410342cb859648060b980aca15317bc85451ff880241728fec6f50e7d47ee38b8e868f131e24208863f1ef147e6366870320ba0cec2048aa3066147de3b283f3084d18de31b8754a3eb178c30d51f38dfa1d5a8f8c6750949403e27b900ea3df00bc1398086a3db1ed442451eb8bb21c4430d51e99046221c303428d80760a328f3c8051031463e8c78f74900308a4400857aa3cb120c30c480190ce20028f1c6d71f1e10928f0c4c72161477e28281471ee9477601591db8276021286cd0d90f79476609a84fd0a25475e23b91d590c214427bbc1411eed474e36f85cea3a31ecc3e651cf893a05d405451cda19e13dc8c151cb853e02b28e4c443060d471e0ab8542a38b056404e51c3893a14fa8e0c02b0c0a46fe7888086a37b13f442551bba26e1aa28dcc2e7014246de78a8808a36b3c548d051b38a0a06328d8c5e30c9946be3ef8854a18f00f4863519d8da24672898c5ef226146b605a8354a357002c03351a9a25e14a28d3c02d21890c0610f83008303060405451a58012018a8bec50322f9461628185012309468e4478824a343014c246809c909b2114426519f8fbe453a863c0b72096431c04b519d83fa0cc28bac0f922e944f6236913ca3370aa40504f4789263d1a8ccc7170ab614628cbc35f0dad46560ab8114a327) (ReplayFast.packedGroup 6 0x419602a8fe920ca3ffa8dcc493055209840af91b90caa0a24775464f87f21bec1c1882f0e7d1926327847d0c91062e96d818b232d4ba605b81229173122445c52e78eb23e0420383e68c8b19043228484a1530ad485450678d7a0c7a6bed0671af94b96107862703e93dee1b486d6905320a47bd52e39052204a970c3610d661dfc8f152df8d5a1b5a96ec6b9063d20f61b286ad07421be4213883d0e454b6e359831ca5b30db496ac6cd06614b063cd83791e714af60708184a55b06dc18352a788221d6236cc7650dea1b6294fc13325454a568e88086a2c310448f94fa589fa4a547d2808880a300ac023916100cd013e0278051103d4a4e2028448a4770dcc3638330a2671234899521f8cf644fe395861a9f6b114c92c47eb91d6009a3c3c7871e7106a61bc878f1f69003e65c8cbd001e35540d48e1500aa3fa47ff87eb08de4196207807300ea03ac083821306a91fae00780331aa915561748f5f011506a604c86831d9206a4743867f1dee10843f58eef02be15548328dbf227e394c097819f24761fba89fc1a91d0e41946df867f1dee1a0c7648421243e44fc76e844b04d2289a89fd21f0fd606a47438eef02be41946df867f1dee12243418ec9084219441c69293227e099475692732537120c0e25293853e0aa412d85ef1de9487e3f581a91d0e3bbc0af90651b7e19fc77b86831d9210843288261243e0aa496050658d0606a4743867f001e3554018809124f2024c8b890648fd71fac3418ec903523a1c33f8ef70842003c6aa86510cd63bd424982a9227e098494947eb801e355423786510d063b240d48e870cfe3bdc21087eb053e3c7c3ee880f05d209840078d5525274aac94f8dbe8fd712340d48e870d063b2433f8ef70842003c6aa865125263bd41548f4914721f74225880f24f20ba43f58dbea52706a474381591ca623948a35267806601d20d4c1a9093238543418ec9092e3bd42438f49092a499c77751a585da3d7c04441a983523bbc2b091a5094d06a6244854b0a361a0c76484cf0352385402992671e8e4b02933c7d9108a22ea905d2ad0a51279e3ef88728353003c6aa80550152482c0b88e5309b229ec0d4909913ce04d46df51a5801e11bc6aa51958aa229ea8b8c3d5089544fe0508ffba36e0ba265dc41b0e361e1265bc4f722e12ca609d8088958700d4191823b03fd2a7e173836105d11fae0078d550d064a7c76447d59dba09a46df470184c6416235fc0730b9201c2175c02f227d06f63ea90bc832f04bc042416786aa41bc1c382568233089413282ec801f4af43418ec905d636fc03e8651197232f40078edd04d204fc7f087d10f921f3c4198f1510c219ac77a90bd1c2a19fc77b841b0e364a9417682e90772403c1c0821f044a0a7c18d8eef203e3ab40e6803f040a097c2c985d9090617cc35480b90916208c27e8b291ca502ce1c68122801f1a0c7648197001e089413f8eac801f1a0c76482eb1b7e4af4130865105ce0bb41f7829f1fc21f3c43087cd1f261f2478987d10ffa0e64015807d197632dc13f8ead153e06f40e28e53026a13f408c825f1fce11f42ec8ef5254e0a8c70a800f00c601140049195015d003e27e8f1306c602cc40f881d0fd6204c35f81e5001e04544118193091e059a35fc31f0d7e1ae428b40b38166035408a41c582921c020dec399005632ec65b8021038a005c78781e506360d6435e831f1026012c03180f3037a032427e81491ca52a7e13f8ead04c20e640158cbb196e120c27a811904be00840e280171e1e079418d83590d7a0c7c40981bd00c6012e024804a837b03cc06480cf025a053c25f8e870332498208cc41504c200ac1c0838d07860f247298135022e04640ab800900c603cc0c980cd1d0e12fc0de841f8a9249820cbc2eb1b7e1a0c7648651032e11fc24184f5234a013420f8ac31ec6004c00e8ead065607fc2de9202883f0bac6df91a5257a1a0c764802b0ca20a7c54f825925363ab401081c5002e1f443e682650ffa3e4c17681e500c6107c7fd51a58d063b2410f82251d5a0cac01f901295870bac6df86831d9200ac3288f631d5a00fc0e6927304ba009c7298381016204d49338118832f0bac6df92bd0d063b2432892d51d5a065c11282651ec60bb420f87011ca604d4561441f805644fc3e68f930f923c4c112812d0292053c7298e8709fa107c1c081170232064c8d2441f883e00ac89f87cd1f261f443fe841507de0a7c1328225073232ec65b825704b607142f781e903ca3bd435e831b063e0a8c94988130332207496bc04900c54b56195803f039a4b4295ed2bd05d636fc01586831d92202c83f81cd010e09a476e8261065600fc968c2070b7a07fa966c323047a07fa95ec80b20fe1a0c76482eb1b7e00ac89f8eac8f8b051c7b642eba5a23a1c9668e530f8a38543418ec905d63ab401d866b1dea42f415487dd101e4af4969c147012d0bae17592c18cd63bd295fc0f900c50bae01686831d9208949688e870f8a38540238651217a0aa43ee87d90fb6203c7c98ff705d6018c210819903263bdc95f92c0a5a34b3472986831d921f1470a86510286024404a803b04c23ab4112866b1dea4b3e85e82a925954b3696486831d921f1470a92cd217a3bd43378f711d0e112c832524d89224932966c03925923b743e28e15259a3a1c0a68090a59b))) (q (q (ReplayFast.packedGroup 6 0x127c16543d387a64b627d1c5e9250517c601e845a8ae317c42b840e581ca3e8a7dec6e51f793e5e23e861a9e9b19d430d4f278cfa186a762ca9914d61dd454d4cd7886e0c1a666c0e1031932fe24a8f50994f12542b08f50992b100c16646338caa18ca63dc23f00f1318627b852897ef0e349038122979302dc7278437028207141c6827909064ba412e83e104b605a400e8017064a08625d0c7170bb6475a5a4c2b5250d1ed67cb8646876f11bc03d868304864ab425641ed997e0edc5fb81ed0f6a2f245a48ba0987f133c8ca4ba188d642b401b8ba101120214762802f192a31ec136859b19ad2e865d08309025a04d409f813b187e329c63080b71c9e040c9048f2100e52d263da8bc9006e11ac22d84bf215a11441db8bf7174201fc1888309061e1f243e78861098a014c3d7802f18f61674666812d169133368678ccd1c2312548be47b5876e2fdc015804700fe0c4418787b518c247448ee47b5891a0edc5fb802b008e01fc188830f23a20edc5fb802b010a04d409f8c3f194e02dc7088ccd09ee1ed2059c0b701651ed61db8bf70056011c0f6807f06220c3c00887b510aa1f5c2ec88d1053e4a1a770c03f25393b160208ba106123b1463d802f04e609bc0428cd7194e04b409a813b0bd230fc6309287016e0e3472782af2412428c9744ec5808208dc7628ca70656404a762c27519ae166c7e94b49826a04fc09d8c3f194e318405b832b02062e3a1dbc1ed255109ee01e809683db01fc1db8c9503da2f24023827b04c20c44187802b252909ee13d8bf683db0edc64a81ed04ee31ea0f6c3b7192a09ec5fb802f04c20c3c1858b490fa21ff477081ec96930edc64a827b17ee00bc88843b784c22d2414282890502329c66b8c7b1d8a2f240188ee1197e11b422d84bf1e4e1c84186830b076e20cc4188863111a145c23a86089e4f04b484c4ee18ae6489c65f4ec5808e00b41128f2716a52d26130807f17ee2d245e480471d8a1f447f04ec5805609843fe8b5318f60a0c7708cd696a70c3c1858fc496932fdc1308ec518f60a0c66b827f194e32fc01a8ba106120c34185846b08b642b40fe84c50b3a1c845a4870316a53b86188830f23a249c2762c07f06220c3c017805325293a0e3cc8fb29c9f05147a64e1182de14140a281249b770e1c12d4d518aa6133c244852899630154656c033201520962de84a8817720946a8846f196232b401980bb20ca3842655c46f095102ee4128d5108de02ec74191251dc102ee05d8dbb0d263b1465587c91e2a1234029809d1dc20564228914f1c9d4cc601a823f039a499e2c782028d2720946a8846f0486499c65888251aa211bc12180790d06016478d908306fe1bc434986c3265f16ac2e8532d88de090c03c8683006e42b4984845b23721b3c02c908326570dfc3785309806e11b479640bb904a02ec6a8514f9e8e453c9845329804a0962993c28925554c96092847b01514c8e84b8462a64319d4255531f808e453a98ec4f70a294c6e14785e921dd405e2299016a62f4b0c3e650b1a2ae3f8281ac497206920964128ee09e93051c3e048259e9200f44128f331d893bb67fa88890a2611d43024eeba2661ef2754c2611ec9209698b8f49007a4c0477584691ec62ae422d8ea90ae616442c18267044a4c64776882509324b3c7084825a6023bac4128451196232b424285f321613b9e031800b03d120962ed8267196232b427a84b30d52140c2848f251dce393c447848f0102209298cc4691e814c5e9808eeb0ca21954776849708d212a298ac4511fe14c4e2b98f249ec711a47b14301853e0c027a4cdbb08d23d247548f638b2a41da7a4c4691e823bb4245804d26023bac2ed802b04e6021c3e887c9111e3c5498984a90ca21a0c3028ec50ae63d241128f6308ba384414f80131e194c4e24c84951c223b9c892914f1d054c463388f1aa61f13dc24488228bdb192c32484130bda4c3629d8756a61715cc22c4f778a0a3dda984cee7228e3bb2983c289156d4c1602688b8a60711a48f8530180824bfe234858d08b94bf602687c9108222e297dc5e904b1437e33e84a88243048486f520b82be12442a784f724154be605b812aa5ef00ac8a452f589220272979c495095544967a08eed02ba3b9c23b91251dd54bc634184ac88ef133c02985db092601fc27b854b10aa11dc42587df10da210c29384670c62027a977c52708ce4bb63128604a5d712c426952db80aa3fa401b846b242e06b4039516d89ee45b28dcc67108d63c6a8d5c7cd1f2646aa8aac4bf2247010422d4caf88d2448a655d1dd16523b846a8826d04ca11ac8568eeb0b363aa250dc2650115057624a8a1a817700c423780bb00f246e403940bb80623ccc96d80bb1dce03cc6568cb10062426423790651c2204b40228f7122aa3a0a05dcec501e632b46588031213211bc8328e111e823bb409692ab04c2125425484a7250a19442a481b31dd63a0c05d85db0552124c03f8cab195e01147a387d70fba1f6c444884b101e226c7fb86050c0e13ec27c82e7153e0ba4319819d0ad61ad443b8417041a05743d851b99ee23a0c0228cad196200c423790651c223d0477692ab04c2087c1218ec5055246e47a38ee70fba125440784a90ca20b9a96dccad196200c484c846f20ca3d04955807301773bb47628e110552239451d82490175) (ReplayFast.packedGroup 6 0x39faa28c0091171086610c821b06a95046a0888ba907f04d441f544fa13643aaa26c6c10e65512e13e861aa89304ec09f8de2a88f0e0497c5445829e10dc0e154438e36403a5c8c5510e7a2e4217dc2fb05ea0962893c67d224d415e0239056a883124486c543f816e050406451bb83a603848dd543d82b249f2a1dc4df249d50e628281c4a86f03fc8605435838a02dc89591e50a0e3e7a87cc67721f100862f480cd1f8a09740109434a42b124c27f8161242950d600b80caa8671cf42935431a2561d5c7f9542f82be46828acc03300ea456403c542d880e19327bac1491ee950ae2af84ac8bab1b8c36f85d4a8530c4c18b81fea84f055c8d05425856210a417f4f5d8bde3d72a11cf1f0c4e428aa10d11f04014a1e13c9286a83f125ca0ec5ef22654d262af88a8a4cb49949a48354a83710cc18253bb86264eeaa0cc2b51fcd505e3e38ab0a0af04ec82b80849fe70ad47f95415825a049aa09c3bf0191504642087c8a50f0714241928683171d7c0c5540f8e7641843b5876f15094e1634786990dc24e12a06c68f0d361b7c2cf85cca8170c5418b825ea81308e43408306a80f110c3428302a80b1c649c44c4385664a0a620cc4118860d52597c653165d500e38b9388a37f46fc305509584f24252a00c59f0ba54ffe00e801700e54ff6350872e878f0f1c12e53fb8bb6194c30150d9808e4362324c6e10c912f260e2847f17914fe61928354a7ef008400b80d0a7eb08e49b653f38ca64fc638b8a92a7df11ec25453ed88de4c4295bc46f256d206e88f881b0de14fae3299208a7d3158497953e78ac212b29f2c46f27c7040c03d53898ca64e22840cfe121022ac29e7c437279d4f8636f86e10f554f7e8da87c89e2f022c78b80a2a7bb05bc0a2838d20410d9e24980470f921f3478a8f93013a027c1b38064a7b74f6c0e143fb856a0fea9edc0e1037d4f6634293d2a7af210445d53d5a52a04aa9e9c56509594f4623784aca79f0a2c1835209827e48221fdc27906050d9e06a83fb05560d9a9e6c47909554f2e09d905f8e2e417a9e4c03320c94d76195935ca647013499153c79e1221d2036c22500da0baa84bd333009a425a9b9c55326e545a626d9168a63b153c98e53c588761ea29e1cf25278322443e99270a77f10840d141cf88aa073c01346238c46149a461c8c30e7d3d867b09270a77b17cc12c4fd382d63f4a9ddc36d06a94c969928afca7732ad45cb5331891e4cc29dbc0b909914ed624791e89fa73f4c1c681450906049a9d9cfcb0c154c96009801502d6050c99253b18152006c064836d03714ebe19380cca75b09ac9c8c08109fa4e429d5c6e50dc215029d4c2c725054e9e122810100f14e964258894a7471c8409b8514a7433c247ec539f828a02ca1f4c3e904960f929cec403088d4e6e2ed916ca7331c849b14f898a9e49ec09e8f88a72f176c2458822a72b176c245884aa72709ac9c8c72123d14e3e10f936c8eb3101c3ac538d82b613fc2964ffd88363ff29c5c38107694e262ed8606a2cb051c8b253878ae6497243fc87710fe1d02191c1cd04fe0c8c10353858e6e1e9a94dd29b1fa54e0e27b8d50a70310141ea8444a6ff0eb40c5537d86260c5c102537b800a49f29bcc00522bd08be11d822f06a94dde0a480b2a6eb05240945373899e14a29b8c0e106a941661359058a6db07349b6536f804e02d4837411f81fe02d407840e7815611e423e849d004e097c05380e7023d4db613f8ee0a6d7056c9b44fed84fe3fb2827c0350476413a92ec27f24b94da60989026a6cf1d2c41a4b1584d62c529b0c4fd26c14d9632c8421245e43529b1c1a310ba14628f4c5db0caa47a27fec26b0cb21c647fe8606a6c304cc289535f90b649ea294c15b09fe14a2917d35f05d93f3693d87211f99401e142838d029648bc8038096a6bf2224405535d816e05245c751a989ee153c8d4533181024cc297cc50525f14d6e1c683e6a6b3102c0c45357880a11129aacaa90311047e205811f03114d4e0a392e8a6a304f42a7927b10ba409a9a7c851110d4d3609c819ea697156c20e819ea6930ae4056840506054d1e97c8154a68b3d6c045418180b606029a1c4fd026a14529a0c4830c350ade02e82b6a67f0ae4056533d82d6049a99dc13f026a393299cc13f1d014cde27e84f71a2d1a4e21b84430d25449e2f49126a66b04ec87a533389164812998c4ff10454b9e2f482b304b54b8618c831502514b7e2f48616a5b319d430b52b588de32b2956c1cd21d5187e33c861ea53b02dc0a4803f0656034294ac509221d43ae12e90eb04b12fde2f48bf6a4bb00fc195925ca51700fc1035283893a05d4056527f8da20cc287bcfc121ed474e37191d2a4eb053c07e81b8a13b123c84e4b2f8e7a2cba939c49924d311bc942516f893245ba910c1412569482613a928aa2b704cc8ad47e182661f828b5c48922d54036040900c9f2b3e54973520785c64b827d2c1351f4920f63ba883ca3f3122493f519f891a467a863d0c708bd457e099915e8c6b195431a4fcf80fa3f3a796c46f1e592d4e0168b5283170d7c0c551d18ee24b7a45dc48d1175465601592749d3309b474c514f806648225c6c345171943be14790eea24b0a0c998511188de3cba0e5c03503951b661f986d8a1471234910500b892a49a27e9c27f24e53f161e391f88597)) (q (ReplayFast.packedGroup 6 0x107c6da85f1097e1c5c2538f730a9204b428c4ea5883e36d49838eda9c17107c6da8ebf0932125c7058ee511661f5c4448d4b1db539f614092aa9a973afc2348f63007a2ae475292ff0ae6462c771441f9d7e107c6a58e7d0932125c7058ee5217a1f5c83f82eb293a3a9273ec41f1a963afca948edb1ec640f4752856500da03e473e55299db611a405d92851dc6549e39a95238e2e29d288ec4210175107e20f8ee3227a3b6a20fc46f083e020c75f82cf0bea09b488e8e7d2a2e1cd4518829d293b3d8c76d511d9d7e09b420f813b16521f443e7888f10c2447476d52298bb648a288ed0ad006e15cc22d8609097e527220fcebf059e3b6c228846b215a00dc2b9845b097e3d8c89e8ea516fe3b8c17587170fa202ec44795171e4a39f4772813b092e40d47f884f5083d2ace79282a9156544161549104a1bf11f430b4ebf9d7e3b6ca938ee32a4639f48818db52a56548c73e95271dc6440c6da813b0cfa437c78e911d09323b947528e0b005e02143e48f15108254a2a95c46b24da352aa93cedb2a4e3d8c75255279db64ac46da8273005e548c73e813b01161f244208f152a4e1a1423484a9262212647728e0b2a53508c53855278bea548c73e80bb0e6a156c38b8567150d548ea918f711b69548ea9184971dca3b6c02084691ec64bfc9ec93e31d4a3b8c05d8d4b005a549613986530bb65322a91cedb2a4311a4a3a551f88d240d2a8ec4991f8617bc163801d003e121405681211fcd466e249919aaa3711ac253551988de4f225a4c2791691545e23793d38cfe4f4a869c01521a5414e13f9052aa2b0c4c1b78fc0941b0b8c50641b98206053c0dc5513827e492aa88c4fd0a960584874550f87aa54361df825caa13390476381611bfd3a6631f84110ea92e7600a801b00e92dfe74c8b7e95672acc4434b9baa06003a5b6cb9b16da2e6c5ce4b7196e22db45cd950896e31d9c3b6876116e1542e20782cc973b1de45ce4b9b8efe1dac5cd55098ece1d7c5b74b9b8eea2e6aa83c2f306ea4e72a82c0531ad9540e139826d1d3554060078da904ce3672965d2cb013d48860199220843702a40568013043603f49d890f6a9ff4cd409d918110ca0004a7ec7d323b5439e142827a872314241c84d519172439c6a8445f8ae6117aa7dc15723bd53e69a39020a28300e48a0414d807205348a054f79e2a3d1a25ec6a9098a12f2a7ac46b02b90d9e3e48f15217a0d9aa79c49d02fa520412580aca9e3176c32a8b14a9df195482c54ed82fa150aa75c093002e43aa853c563214d53a63958664a9cf09b459487d10f9e223c43090cb08ea4f2a915c55f2455539633384aaa9c700ac86254e1a0ba4b9aa6fc28925515376015808aa9b705648d054d981121f443e7888f10c2535e8578608a6df05347b9524f839a4dba874c491099e43a492754d586f21b0c3d086f0a6ff1dd49bf51e7863a479c115487f8db615ac43f54d3a9a609a41328ea2a9a73af41378e9aa9a31a9c34b84c8a99f166c91340e3807e0cac10340e181c2038c05454cd8ebe29a2a65d40f1511532638b8fd0a98f02ac20780a8a98b1bec1c145398a7214cc24254c3826a0212a60c04702b2456c00290d8a77f156c9df54bf893212aa97ac04725e952f636286f0a977287450a82db141d52e6021823922e504563f18114a96f0c5418c816b0282048aa5ac6970d4e0c4c18c94b389920342a56c505062a0c64a5654b182a24a02a55c345068652aaa57c315062610dc14583e08097012c41b54a9853e0aa4a5454ad82de04aaa55c5e9059a502aa54c317062a3f9c66c51b7902e231a172d1b705c9529e130920ea94b0a1c907c317062a483aa51c41911c5524e19c834706260c64a4954a1883224c212bc34506860c5c18a825704ba17bc166549f862a0c4c526ca4d14a60e8c5344c7d9796089463e5211862e0c54908549d88ea145aa4dc451007a3f22a0cc317062a50628d9c343068e0c5418c812323664b82a4cc317062a09f4907546184ee51828b9c317062645caa4bc1611855518611b9460a8d30154a34549586720d1c08549cd81f22732a49c10b01914dd6065837101a10e4605b839126e951c609e9470a80b45b43e4459384ea5012194c3290b260802a48c0010115523e9b68d48a91b02dc0aa5191843e4642a45c02d20a9470e282817d238546568ab9194a913056c8fc512d8bd244b2a43c3810255521624584cf260a1cf4a41c84710da149a7e2cfc501a152060be92f8a8ff02dc9ba547d89fa04cc82f547b89ee21364269304a8f313dc8fc8157216951de0be90b4a21b00b488653fb8e2e4feaa3ac683095151ce1b48228a8e31c8428c50c3a01a430aa37c4f723f151b645f8ceea21b3ca4139910ca8d7051c7b9546988a200dc7e4452f89161cf42a884cf0a5d519e7b9803300e6030c2f852e784fa4b9a925c02f2495275e27289d6a8cb403442d4b25806e11ac8324aeb96362bac0f08b24a8a3133c0ad852909fe04c4434886b0fc62114a288114830312740c0546397b22f5c1aa51138566444aa30c0352851517e66c8cdd06a93e6634a8f98a8bb1cf4544545b98ba317c1aa54018dbe1b8c347869b2801516613c8258902b04ec40a5457a36604a2a2ac3db019d471e39d91c6a577124c86c422d846a08b41aa527d85624aea455c159115649f2a29c13f0276) (ReplayFast.packedGroup 6 0x320e01590568b33166420f8495250a320a82fd099255604b413093b30a31320e5128599083e1254253855f2a4e02ea2ccc59917cf12645f3841f09ee53aca7e8da70276320c69e91dd0f9e2184a9f8a2520be462aa9fcbe729d654ee24c928499072f9ca758c8319024f22a75c41f29d611bc69e54fd97ce107c27b854f2a3a3b0c24c84a90ca23af47b98ab70be22ae40968261051212fc2b98a250bb6144c7e586048c834e5c443463d8906151c31e86410822157c3aa4d4da9fa21925f3cbe71b4e3af46418d4d24da34f25f3cebd2a3a3b0c0418f73156e2f9c09694f3144a38fc2ac808109fa54ec25f85132a7b4e5c42d553b88d217c2a9cc46d00aa519aa9bc55f207954d62718512a0e713f48399342aa63155c38b9342a01f1c5c80754eb89ee153ca7191f91b4e056ca75544182be5102a97d13d1d7916668cf8dfc8b0f17a41418fa3039a186430d85990b0e513c38190170d52141c242552d9ee239baa75c7c51c7d034e029848d01a553968ee813b2071535e0af919aa2e707cc8b942118422009a357c6af0dad53163828752a8f30cac0e5545184260b327aac49f1ea94ed627a93968e9b1d342078542a0d741ac05441ef87b21cd20f3c02d00c5001e0f7800703cd43ae38690eaa6bf1224a2852f39ede17c2953c46915714a067fa888929ad4746244947a8d3f1a4434f859ea31f1e842b35185a31e1b5a873c3ed07de28da464c62511914396310821ca0cb3ef401380ef09b1232639f865f1142232274ac55f25e538d60a9928098d3537c7b8906519363dc474a826718d23a4427b803921ca37b40488153028e02ec71a87212a3a02049da8e96a1cb326c7b88e9504ce31a4748807f09223a2c7b88e9518d23a4427b8c9b1a8e159c05d872123d2547c74b4c699ee231a47455065a00a39b2634c4691ee22ae42f884c508a212546338c69254d3b4e4458f249d9b04cc3f08159000a06743fa91489a8f054c8734c9d88de419264dcecd1a8e3b4c64d8c9d207f1144020849508d2116c22e84c5254d3b6624a856102ea060405684ab2356474426b4ed78056439485145e58082114424a846b244e116c3679185098a179273cc133207d392698f8e078fb221149824d479a8e36c47b88e791c0e3b6401c80930f8a4b2472480bb01023b5c27b939726bd381ea3c8e071a8e36c48cf8f711cf151e66a38db127034b24a8e4d47a70239e4a718d471d9a010464d8c9d08d62c9422d952d1c0d4e067669479260a351c2359380a8f3133c766854b0912211c4368c6102ae210c7fa9479097e433c09a813f1c924e7c05d547990921f1c421907f0082116c2358d47009a00ac03294c301e622f47245425892a12929c0c15d19623b4c45d8e06a6df07243d7532d8a12141c84f44b5896a12cc0944ed785123b5a98ac503213d430e27e813321854a9e8be909ea3db051c7fc51d18d42140474c8542a35714fc2a085031d31468e440889ea31f48cc32f517386de4b5287ec31306de0d52863c41121f940de24c84a496a3133c5a85001809a47b49824ffb88f611f43874f9d8d663e748cb4f8f884a3e3c8cb4f41867a0d3c0854f0f944a48d45bf8da697cf17a4228849d22fa12142828be71dcb0a24a754be797d217a4228849d090a2f9c8c2917d1dca3c3c87190369e1f1274774c67920013b962f492d896e31cec5b84edd892e5392760c27928493a9e0d3938097ef0a1c5fb483d87da20f273fc147218d18d624986349c1b125c98a4db7816e463a1fcc04322e50ca61fc94c4847b08f41944d4da8d22c9208fc057023d2d262f78b4889730da48e840e981d212e244bc48f112d18ae247862a994b1c142424ca38fae41fc1754a259dba3294651803d08b628947b789d0944b328c5128d4d01f2468a652c4691db9328e76e8f63194a15cc6db8ca3144a35340158ee51d823a9c11282eb23563c3a652ccaf1db9328e76e8ee51945289676e8ee5144a09849558db719473d8c5bf4a259dba28946db8ca519462c9470680531dd2125420f84cf26de482c73f4ee9994a3b746518b251c1a28946db80531dd2107c267920b23453ba676e846b09521944a8d8ee51d8232946518b251c1a3d0477482a929ea157c73f80bb08423fec4594f419dba11ac7a04e118ab24982512cee51d82329476e8ca3164a3834041846b1ec60a7470894f52a2e107c7a080bb1dd20aa439e8a25254e28ca708cedd194a328c5928e0d006e11ac22d84bf244e114473f84c5213e53fc708841e9dcb3b74a3c8e7f265a353434184691ec612a47538495005a3b92996cca5194600dc235932d0d063cb4121805900ae3da418282b122b154a6262909ea8f354c4706952f1a9a54a424c854b28f154c6a988ee908d24c42a98d0bf1b6e54bc6a69531083e54ce234815caa63124c03e84cf260a211c424854b09ee51ec43687df0a4e18bc78f552f994a11ac9ec932caa5b12fca7f552b9e2a536aa94cc43083d5276029874b0936034e3268647053e168406951a39ee239fa772d0c5083d3b8e248807f10453b6e16482cb21ed3afe2af841e9d4b124c80687c923b60004002915a82ff05fc1c992f89c1702e42ce4db58bb6468c7924d4b88de3d023dac6470f6a2c6220fc41f1dca3d042348eda883f382c20f8db51d4a3b8c76d84691a9622344308ebf231702ec33f84a89d7f)))) (q (q (q (ReplayFast.packedGroup 6 0x154955803121323a9c7e482850d461a5c1a1867f0d7e1d5439881a5009e331ca96897512ee1d7c4bc40e58cd607c40728be32422321c335801103e203945f18c91192e12647b9812d0cfe11a464d85f1094e12fc2a4871728063f2c28c422b88d2321a0f8cc970bb608aa072c01103e203943288bb50cea4704648422b8cea32420f8d469190d03962b98caf190d004633586a3068a0d0c18b831506320b340088c971812124c0f88bb5008e03941158be31fc21f2478a809d02ae097c23e8483025630bc8bb924d189232342b085430cfe1d52115c573254e321a072c0110ca20394648866b192e176c0f88bb523822f8c12b82850cfe32020f8c67f0cd6004464b80e51922176c604807f092607c43288c9b08de321c913803707f2116c2b98c6b097e1c5ca018a5b112231243e9855b23de417c5f140e58cd652aa008c0e50021077e51f8a470ed229220c5cfe11e223c92072c3450cd61a942d540db844a04643b28775162d004633f866b2956036c00881f10cd619442348c11177a330402382a91f3a03941748225217a1f5c3ee907f1112226c7f0818b18fe500c63b418b8316176c31a81df17fa411ca9341df8eca4e220c5ccdf17e6106c01d8a25052a50a206dc01106861a8c335875503e20d1416686510d2e0ce418b8315062619d406d825704be17640c582a929522f2c67081df04562fe4451828518fa111c3988ca90e322c0a115cbcb00563f4404387190fa232a4407827f18fa0bb20efc2d7083632a41428bf900563f443b28a2283170d141a1866b059a28ea072c04706860d1419c8347101620244448f15217a027ca2f8ce108e6432a06dc675068619ac3288339184230746138ba70bb6036c2238257050a2f4c01594c881b719ac33a865118421a8c34b825701b6301413f8a8a81b7095c5d3802d183a1a8c34b80db17a60a1454540db8bb65324613401183e20d0c33586a303161acc33f86750eaa004461386750cfe11bc35286a30d2e013c2e9859f006e116c9238a5d14ea1d94762401186861a8c3aa846f068a0b340088a00809f1a5c19c86f080230aa403f80610d4a1a5c1848315062628e403c8a35148628dc5248a0f06c2439c1cd86db041a0ca44168803009e207c1158f4703c2077c0eb87d7148200442cf80db006e116c0728a3c940333841a18347068a0ce4a2f846f0d461a5c403c72f2a451ace0f88345068619ac166833908de19fc2268079036e3c2ca05418b80c207c4335803526fa50a43088a8d03150d6e51a839b146d062e0ea834506860b34351869706720c54189867f0b72111c398818b0d662bbc5998b39167e2d041ad86b914011ace18a831315da0d845788b37167a2d1c5a2839b0d66201a578c361062a0c4c5788b4316762cd410683a10d72479a578c31506261dd49bf80bb07422cc2576caed15e24dfc579418b83160b5c57a8ca9055230320c5c3430d461d5418a831303162dcc5a78b7516b62dac58283690d5a28061d18807841a479a0c5c18b14d2082c18a8313100e2d345ac835b0d720e8c8f348078d5a28043af8807116e3dea0c5c31506262bdc57d8b0116060e8c0c54a8d83e200d413f942895171cc4a7e41f18ca219ac2de8a8b047e0d141a182cd068e017c18b83150632095c0f8825e95170d1419c8247244e087c6438cc125963042520ca8b148218c454655418c261d7c4bb537d806a4df2a7bc05329ed54fe6378225177154be9cb87c8a597014c7cec48d05524b2a57cc35f1f392bd618a831315f20c5418983a1075a2bd2a96c41b08423132640cc9b0d461a5c1a18339062a0c4c223873119021c64528949e9b632f3c6d88bb8aa4f00ec9be4a5b8c0e221c9878823191a13f4a568c2e94a329441cd8a5aa9fb309c6068db18836527a542ca85150e1d7c544467388a21154240859f0ce636c2a75c3bb20a551fe38790168a3b1b8428e510f8ebe288a6d8c4510c36167a61cc40305ee113252cc4070ead281e24e908693df36c438b8dac93db51fc1c8910e8a3b4eac36f86e50a3a30e466a89ef13d90ade1a882b693df281c52c810f13d21dcc4f74a5994b61dcc52b4a0794061dcc50449ed93da29640878a06a8af155c2a58dc88c3b120430e52b5836e1e8c226524991e2237416c88d895c3139c479491189ae14042a146299222009a1fec62907f92b7e3cf844a95af018408549f193de27c43af89ec94030da4105822a8a4b1dcc3b18ade8a3f467430d451d8a4a147c505851d1401147e28f852114fd2b563b48ae095a72b4c56a875f15ad488634284aaa31704cc6eb4525951229ec2928a02a0eb09dc80a45d78b1e175a82bc71b20ea28923f0d14d000a1f82761cdfd030939be0db810a96271d7c5894dfda8ae048a6d3c481004a097a073c1d100ba039a69ec2750e4253625f4cd3d17ba04f45f44d3d827604fc62747d5899e23a22ccc05d2491136626e8a90842b1f54135826d1b65084610a821080df16647378f711b4e01f475e84d9083e01bc69e8dfd144a4c647618e3f891e176ca3d4dfda6023af226ccebd0b3254cc737406f80de166473794f51d7901be0378599256e39ba037c23f00de166495a8e6e80df01bc02b841f1bfa1364267952f053a3c3c58f4dfd8b3254b25f3c103244116662cc8be708d63af25f3cbe71bfa34f407c848d298238fc64187c51b4d) (ReplayFast.packedGroup 6 0x2ef4015862b197209d404587cf10c21c8408880110d460d0c28d84f728861454663854908864064a0c875a834b0234315807d19720fe45de81a5092a125c6598e3f198106960888437011a0fe45de802b0c5632e40eb8cb30ac251140a780f3295e06fc0d28175210230420ebc111086e004428d84ab011a18ac65c80110d461a5c1a183390aca1bc466387570e5e075a315d4990221164e1a2834306720d1c09994628a1b176c249885487f31434088949907f11436a30811087f3023435286970b3e04441fc862100221a941a2846f04864cba26ad1330f910fe6088808d27da3302046c111002201ec046916f006e46e423584a908b6125425f93e307f2308466794ff18c50fe68b7801108d612a424a807b006e116c25f84511f9201149f18319062a4fbc1a38343031a04ac256854909aa143409d83f910b63c543158c1929b630da286c4cf18b1135618c8315002211ac9f784a9092a0d1c8b7834323724f8c0c6812b0d461d6c35384d7068a1a942d5831709aa3004a4b8c5889ab0d1c008846b095212548b7834300f600dc22d84bf08a23f2402293e3031a12b42a4813b07f218ac43294b9227a31d43e991ef19950fe609d831506324cd428984f509fa04ac61b43f784e64982046c08d00220f8e2348f44870b1d2c80c41d78e2e075a1adc4f71aa10ca654789d714f901ee234807a831f03e44ed407ba24642fc00886a50d460d141a186a7068e4c4425493ef17f216ac92f849509322fbc3ad807b25c2063c91e84cf062f2b9c574862515c901ee00884a909320d1c1a28451018601047e4807b00bd0c2623693e2852b0b3412f4111990e04447b18c6a845711bc9f341118456302424c8110845708ac1a28343062e0c5404c82cd04be11f4088c111002232aa115c1110022125c65541d796e22db45ba411184560ce45da8011068e04446468495094a1584624810b01f22742088c3470d4e135c5da822b005a0d140ea8339048e2e7c184831506264c145a88489099e211c4be8b5d160e21b4110822703ae40042a584f718c2149c1fb811101b21bec3d8882b070900ee964806e80230044341803b052a32441ad8c6b04e609c45f1832900dd0d6e0088261062e0c4c945801104c20c5c18985bd007e07fa176c1af015100ee0088261241e0bb401d801106b6099c1358bdf18de0ca6341801104c21a8c34b834306720c54189867f06510d6e176803b0d06004413086a30d2e0d0c19c8315062631dc5f9867f04c62894194c09502a21cbc22683e285db00ec008826d04ca529c63b403b802209849078011007609b41348a2526da16f492e403b8022098418b8313007616f4945403b8022098418b831303fe0fe401d8bea852b529c00841a584e631c2008c6830021039614f80db914e3f82046c04108a20d145c5404f8a1a4e5a008c6750022126433586a306861a9c1a3808d19b2013c33f875519be036c0ba92830ac2135c8d540db8d4e0d1c66584d50e7a133c53f404f811a03940278bf306860d1c1a2833928b6004433f8cdf0842003ca348bc50ab603e4a72408d8cfe0394008866b0ca202340d280db18ce0a54a348cc6852b0a545e740dba9ce0d0c351875518c6036c3e88fe1175e51a462940db86720d0c2268697068a0c54189888f101e48a42c98f250e2231342b983e304fe31146299227048e2ebc37880da852b41a47d541df8a9e31820d2c08d0cd6039400881a519c2176c0ef8295179e3eac3e488411db24c146694295893207c623784a683bf19ac670807d0022128c2b08cd3091e32c4a3d8bce834b1a8c34b81a50946201a0d2c011011a19ac1a186a30eaa19443528345034a3ffca0585d91e1616ac0f884690b8a2ef401582951fa2077c318876315010a560158fd115121dcc54c41a5802219ac0d281f18d4e0d1c76c84d7187e333a0d2c29f0022039432885db034a225484e921708d23b6465941a58bb60bb2046c66b009e00443288bf917fa023414f81a5052a07c2176c889219507c60f89216852b176c2b08bef213a4d3ca0141a5809e0d0c0728339089a2f6c5fe84210d461a5c397907a811b013c33580e5002202347ff8ba317f22ff41a186a30eaa12643528345067202b42d581f1034a11345ed842114d618c453141a582ae0d141a18339068e05d40b58bef28c613fc0d241f188d22faa046c0110cd62fe42ed8bfd01ca1264328834506860ce41a380ad091602340ba816b17de518c27f909d01024e920d2c499094e15248fc408d97fa0d0c19c844d17b6108451c404fa5924aa47b6866b0022039419c900509321a8c1a186a7068e023400f81a5015a0934242804f088a111c99285650f26142c26b8540809f0a541a2866b002203940278339048e07c4a4f953f142907c614a83450cd60044072804f0672091c0f8841b15ea19fc6d8822518fd0a5635186970e6d07c600880e50d461a9c33f80bb2a5a4c9476c850a834b19ac00880e5200a02341a286a50b56013c19c82470d461a5c1a180a51d4e19fc3aa8731034a07c457a80bb1ee254b20f8c31506260b5c1ad953e834b0694a4f953e834b0c541898aef15f62bfc57b8b05160618c41d18ca8811b02341a2804f0672091c24c949b01523f24753867f034a331c5de8c9f0836089449041a58d2e1a8c3988c7718de31fc20d871912ed013e19c8fe928d2)) (q (ReplayFast.packedGroup 6 0x23ec5ae890689b71f544cb845324b2249c26d84dd132226aa493c451004a00644ce84e7134a447c2e585bf129a0814493899f16bb078475849979302136c274897f1f6a23fa4c8c5c527991f562b0845309a611443ea8ef290bf3dc44c784bf08a2006422980230992264489b847f08a2008c42f81351cae04947bb81ad16d92646096885f96ba11446ac802b08fe11e442f8ef30ac23b6470c88a921e1263e2288dc2920326444cb845309da13844809259131d2d765b88b6b16b92dc623c81f096db114422984d31de6133c2a5899c96d706cc2b08019003e01c403985cb08a6134c46988f309ca23a2570cae10fd5240e26e84eb12052d76228801908a6008c08192b2921f243c4ad83a712ed2d6e24e902296b3015c26b4b51867e3ea25a7d18909dd2b261cd83ad15912d360a2816b17ed2d1e0a2816f20412d168a890269687154c9af428f851e3c9a5a0c0cd276e032259ec67916792cfe0aa80cc967b1594a5f4b3b817609a464d4a0d941a28b22b7c4550add2ce6982941710912cde2f88ab9097e15cc9d98516966b19541368f9d055200047b0435f86be1aba599c1a5011a314a591c4150ca20b8ca5d4ac3839a09fc56147398e7213a42768b229663141424e94ec896712cc264481d880a100c05640d581aa0fc440e462b88060bcc226422d85e608b218ec31d0c563c12597c77905c61092414c82911592c961ee917285f30dd417c8446960b0db41e784449233189c97291a30cbd0d76582835c8c6f329431b40afa2ba02ba1aec35d25b923e648c891d09ca23e2378c3790de12c5e011801901912c16414881296070db41e7844696033ebc9ab46898b3618622cad17d209115fe2ca925c8273106409c91a48afb15f4344857e95ef00dc22d481588f6129a352c2b528b1115e27e813704e24ecc28a40e39a2a04b440a813f1a262bdc9808d1901c6115c3528d1d0aca11a425646a58d4a09fc68746a59a32010403e802f08d2200c2b986a51a224c449f48d1b266e1904a01445781c601047b18d0f005e115c68e8469100615cc3528d1126224fa468d8f95165e345a352d3c121a9115e0208bad175615943528d1108d240d4401845b08ae346a352c43b0aca511466b9407037e041410986a495ef19d457b8f631a1d115e2b98457146e485c67c4af79a322c0438b8af6960300bc096813f1a2634640718041100634643288573237d2bfe0208afb88d2116a57bc67f1a39038e5d68bab04c209b41398d111a1e49741c78d150b3a13140714af58bb6208a579d0a91c71187e395861e95e3515406546658e560a1c3324aef8802100c7f34aed890200942008ae98806097a573d4eb040d2b96540861a951f006404943c5878a0972546c67f11e12a2e36584c88e4b1c94394901695031c9c396901694ff13dc38b914294fb074415f92fa94c7089401681bc94b7082c16c947294ab106c13182e8949313dc24791d6948f3fd442591eb0a29290e27b8ee294831c5c9d9900e947f1a0c1f14a3d897e4c2a51bc26d1e4a221c4488f150fa63d1c00092709447099c03746e784ce089437343e1a89e186a1c5c147228108b61ba8213048d038e195804127ee03440718ee1017202d42ce822d08520e2c1f04115822a1f5a305c26d0c1609947348f631d0d08be9b680b5045d0e3e2f9838f20a5182e30582650b1e288a51ac4950a021212511c58d1cc91cc633a858b0e62186a50bc38d04ba074c4f64a0f89fa28062ab926a8c17098430548a381d60632305c5e91e7513c6451860b04c213c47148d7704ca09b41348e271c6238ac0e6858f01c5228e30584f11c522804715826b04c6228c7184a0189e238a43058a011c4e099c71a8e3094033aa430549dfa98e06224edc4972265228e7b38e2690bf4c1442f90ce8c17182c4518e26837b011c0de460b8c1638c49808e2c93af13dc86a87170a9a215e8ea888c8dcf1954967460b9c5a182c686804d09e238a411286e71aee00f42348803263238cc32a8f9d1ba21264254882d8b7a285a305c60b263238ca305c6e71aee182ca9c8dd08c171b9c6bb92270ae611b42788e290552195445987d70fba222440792792556182c1748e2b1476092c1d08a548dcf13c471486e722123432373c82d0dce38ca416ce2d005e30b46158b25092e19ac6e88087105750743e446e7805e38b401b84f11c52200c2b993c2887310e43d344f1905620b47188c2d13ae34348b78dd100fe38b48dc803708b638cc25f85db0d06090c98484ad095201e402c8549092a03cc8418e2f0dce45b4267885709e1275e4518e27105a38c4a3a84951c5e4ac46bb92fd12fb09cc7f048a79e7a4342451cf631c59215688982b3003a3c32416d0e11c5920ae2348e2c901701347758066900f08fc9b6480388d211723c9c72124d51cc639386a88e33277c4f582e313c51afe01f924e8d730c2c1f88f230d451ace1bc87a129791a9e20790dc8d4b103c9b846a38d720eb418e46318d8a4caa077c0ef247118ae43c881888bf12fc22f42338196033c19581548203040402c8057274d04060398075046604020ebc551290906960468111034a4ac45f541a5811a0fe45de802b0c5601f40888cb900221a8c34b81a5193e1cdc13a813f01161f243e7886103ae32cca568c3309fa54c46638443214e4e5c66041d7811a069464f813f07f2) (ReplayFast.packedGroup 6 0x13a449d8613137d13a63b58941127d106e645841b19410f1e240802507ba0f1a03bc0bf043e0a4c26d845109d214dc3be80770f122a04643842118a51e26645842118ad01de10f80768efb11443078a8119162efc1128c728a6f02fc10f84e90526136c228877d0a6e3af42108e7b00ef040c00c801f08de01da3bec31f0526136c2288aed0cc711442298557151600642298023019e034492c81b31356240426e899c8c333ddc720460f990e2ef41128c708a6f3af46a482251d4513a601280190b1e081205fc663017e0c7e36084510032114c011911f1f66132406740bf8efa198c05f85f509b6120422a845108a613a430787891e0e104430c85cf23e6092c592831f0f021dfc4d485371346137430eca8b13290c7e4d989bb12c225542b5835907361af418f460f89b61df4274861d133e183c497892b0b922622497c76b125e17244c6460f890218644a089be89d31df4331861d09b6183c27486630c2a162c2408455004a114c4b4cf7d04b91df633180bf0c3a136c240845312421df460c89690dc21e2437e8619241e3e7a4b4c99f12e6251e2e489668efb1874490866309b6184c4b9877d128e267a3bec61d0cc624843098973017e136c20891f30efa25d44a3c37d1e711df622884530efa25b429b896b09ba2a2c4b446638c3a136c3318c2d0eee17242734945938e1d944e246638c3a136c490892d16ba1de449485c5124502fe30e80bf1242136c240802504b2097c5e586630c262514494877f1255198e26d892d17561de478489290cc6486205fc481004a097c5e580bf185a2516381944c817f2f2c240802504be096430e84db08aa114c05f89750b6a3c247c08f7d2432198c61389730d961df44b4896d0a6e30222dac975133e25e4aa08972817f18742da8481004a096426d80bf133e25044e389bf0eca184c4e249418eea1dac4e48613138502fe5e58481004a097c14984db08f23c2490c86630c96309c2db898708fe11443bf878305b626ac75e80bf21722bb22dacbcb0902009412f84db08f2250461789471e12486433189430c961dfc2da8944985f1db43b589430b8e2512616c4810b8e170430b4c2b95da3af42108e7a95db106c20e8e708c3b0a4c240802511b20dd45f188d915da0a1c30e4c27890211e4331864b0b62185a30ec4810c3616f430e4aed91b20dd41498481004a2bb422383c187820f5c12e4c198902171c2e08618981b1dd447945798eea1dec4d5431f8af221ec3dc831e981313744b54bf7890200945f1d39d176a111a5efc287088d2f2e2408025050e09625dac40104bd2eb60498b7295770cf455d4bab925a1d944974b9f8a6e134a5c5c1b701912dd637086fd202d1a8e1ac86a296e7534c6d98da904c636725b8c98913161d7c4c64b5d925a19de49087751255139e4b389890eea262a149c4db0cee0a4c5ae94a509cd2d7624082910c361b7c3708b5d133e270c4df876b12e52d761e08b5c96d7136c7c3923b0dfa267a4a6c48108a618645b586fd1f3d1dde4a689c1137e1dd44b947718eee26ac4d687711351245648b89130ee224523bbc77713821df44e247778eee1dcc4df4b6d9302262c3bb898689d3267c4e1876b137d0a4e26d8293293213a2149c019052619dc24090ef08a21b7c3708bed18e63284137827d16d724fc49c876712752d76240802504fa09724cfc99f0eda1dfc4e344e98cee09f42744ae595ca1db43bc89c895cb270c3b289c0933f25e43b38974929b25344bb877112e925363bf87791389249e26d88fb91e61dc447a48e9a68a1452315c1351c9513a6240802508a613a226dc48108a2009422989270c56331c6648ef709b619dc27444db88a223ec6e184db1d1618ac77b8cc9198e249c24088e915023d32315c94d133e18ac26d84511d16356401590b104ea09cc05d93f51d6126960af914a933f23ec2288dc3193609b449388da91d32cec64d892709b623a405d462b8c562dc2474c44b294118ae00c801f0c563cb464d462b924e136c47288db094623c417082d505be238c46e88d906ea18aa276c45311e613b427088d324b223a24c9c0250032007c01187ea929711fc23c8fb50a8d249e22889271df2252c47d8dc304c2007c04487c913263f0c70c4993890211e433591329297114447d8dc309b604ec745492788a2249c4a582871ded252e22889931ab2252c64d8cc9198e00644cf8c9d1c31267e32a845111f6370c49382610032014c7ce8a371166087c2b987d71faa41fc1758eb09327136c2288e8b11f6370c01591571325265e27e93969327114447d8dc304c23f824c8cf9f0c2d252e13c892784c2136c2288019003e02ec4a5894d1d163cb4493498f8f92256e78a88412845253647d898e9297136c2258c9b0176528c26d84511d15249e6ac802b2329249610b85aa920f23bc31288f6920b0f3412e41ff878a07fa47dc8fb09b6241400c8091012645c4471490591f6241c48280ba920f006493b49059936106463448fd92920e8c4ad48fb80323cca42fc02d21b11f5600c809307aa0242275c8df07362382274c6190c36426c7cf44e789020a4457244db8faa217c22880250032136c4bd8901223e172c2df894b124a08145ae899289b71f5442f80190046265c26d84e709d213ac4d5911f019d139e228802500322414273890b223e172c2df88fd040a))) (q (q (ReplayFast.packedGroup 6 0x7fe22884db00ee0bf43bc8203083626c44a981e103fe24a217ec7171d5907fe2e5898683c7114c5cf41db89b61de403b81ff05fa10a42e38203127226c40f1860103b6254a214c0770406114420d8929127226c430081dd1d59106e03b84db08a20f4e38b800e83ff114426d807720ae1204012801903fe114426d807720ae1204012801905fa17041e2820685fb136c3ba8711017e1204012877705fa25121e0c48111ea23541a1c0770e6a0f7c012890485fb0bf412c43218da2167a17ec481004a3a64384825c85df114410e8342853721f4329874085271b14264420388aa1144361859e83c7120401283c52475076e228800f1d5a078c49c40bf817e080c14d81b50046076c2038019036e0bbc149844685df080c14d81b5004611fc0d78125017e076c7848481004a097c101829b036a008c23f81af024a02fc0ed8f0909020094177825c83b702fc03b873503b50bde26f89a283b7080c14d81b5004600640db80bf03b601dc26d845120ae27044e4876701961acc4e2429b83b64f3205fc20303b60bdc24080252a1a02fc10181db08a20064229802301a22a2c14d40bf8902009405f42f7879e0f541eb829b89b6006401180c901a206dc31887708407080c0ed88f0840701dc10187350406120401283c08407080c88f89268407136c10188fa852b120423c84032859080e14a83790536080a176c5fb126d080e23f82ed04064ac40aa42ed828e0524224929308024d1a14ac295162e11fc01181250406006400f8f2d1ed50a56101829509b6076c58b80190046034431889150ee212042288025003e35f455a856708523cb47b5894b0d4a1d5214ac0190121080e00c80230896080c8b883cf077a0a54846844c852b12040128ae8840712040128203089a100c12c420388960db41bb8481004a0064011941304b9076e0ed829503b6006401182f7040630e41bb836d05da45c406442ed83b6080c61c836d06ee0dd410e807705da0bdc22584db08a2009400c8321259a24ec17e893d0ee61d7c49a893f06873a64251869f0ba50bf600c802307b20322101c1db05da0bdc22584db040645c41a142ed83b61204012837918720bb417e825885db076c1bc8c39090200945da844c852b00643ea809305fa112a0edc29503b60de417e8bf70b8a008c00c8479094e1acc0db8af0852b120401282ed00ee076c2e28295004a0de4240939d04b10a565478437064224ca0edc07703b62a3c14a843711b60c862288481004a0064190905307764b4214ac1db0902009417681db151e01dc2288019052a541c9ce836d20260c8446d429583b6080e240932883b701dc20d873505fa106c55d8481004a19ac10181b503b6325412f840116060f4a101c66b05fa2aec26d8481004a007c10184070eaa1d6438491cf0529106e1e783d507ae106a274c63f04bd106e21584db08a2006422980230cd60f4c10187550d2252ca1e9c01900462e2a1a1c3cf07ae006401188f311ea1d7c47b80c906ee3ec2198c53b1f010c865cd950085ef0bf4240802505db0bdc12c42d1936218044e0429b89020094a87429386da0322101c203052626bc3af89ac85271da43b989c8840727144e387631355076e00f847905d902fe1dd825c80ef19d403b848103b6185c2c586f10902076c30b858b0b1e186c03b829309b6114c3b8829b017e080c7cf834d17bd080e26d877105a2112c19881b7040502fe03b80bf043e0a4c2288019003e0d0c307844d036e01c2168c4810c360ef41ea83cf09b61dc423f801900461c3c2038b8b08990a6e240861b00ee0a4c00c802306ee0db410183d50191080e26d87710032008c7d380c883b702fc10f829309b6114400c829b064213a40ed834106722a045d6894c83b701dc1e98203017e0a4c22885791272254c16881db128631c4639841a89d30a6c05f821f0642080c274857985be236a274c07706f21b7c1e98203017e0a4c228893912a60b440ed894318e2106e540939c853701dc1498481004a0f5c14d837917c50a6e149807707ae2aec05f821f0c2a17d426d845508f2173c20d85ab2362100c9ce8b0306ae13a414d89b713621d9c4d944e992a625543b38958883701dc1eb82930032008c20386fd1606111c1bb90e3019d01de03b88e28643009400c9266843b115431d821c8537078435e857d10f61ee4190410f821e392a101c48105364b6414d84510526322c6438077017e087c26d802500322a0420d896f0406184c4b984e91d3608147c386fd223e16d2274c1d503c22dac4a4420392de087c22880250032080c49881dd1d35106e2288293190e322c540844b09b62fdc1bc836d0cc50a6e22882931916321c240802508a63e7c14d861521350a6e2c5807709b6120422a802508a60f1c14d841b0b7218444b48b708837136c03b83c70536261c5b694d5124d0a6e228829308a6162c26d848108fe115400c80230b7e16ec30d8927137e27043af89c3080e3df4581895f12a60e8c75e829b07aa36a448981291c8204bc08780c91ce206ac48d43c792ce106c2df877680ef136c20a807709d2106c1e345378b7e262a274c07709024b6220dc5bb0b72139a1e3c7770b7e262c3bc8986863f15e44e28781135901de05f829309b6114418f807706261b341e3841b202e1bf438184e905ba3af41ce89610ed62592274c415133e) (ReplayFast.packedGroup 6 0x219c1af431d8d6a2a941cf89bb12aa0eb418e439f8d6a01dc3ae86d726fe22d44a888791e090da60ea82d103e60e942fd83aa86af0f9c47883e708f212a42e588f3042e084c17d8423048e0d5c47a83e708f212a403b84510b9612042e18617073e08b43d38411279a157c3ae86d7116a22841e38ab50eb618841b4865a878f22bc438821704260bec211824706de0ce447a83e708f212a403b85cb0902170c30b839f045a1e9c370875d08aa114c36a8f7d0d521bcc47685fb0e4623f403b875d078d108e1f3847919550fbe47685fb11e10e964b989bf26fe254a116c3e7279a01dc10b84790952159417d8375080611142378481004a006411685c304fe2b9a1b5c8c3232d085e1f384790902085c32683a505f623d447b88dd11e223bc03b87611f76231c44088b125ca23b42e087a70f4a23cc35686d7232e0dac46f88d3062607e436881b70ce60354582421780ee085c3ca878f07890e9622a8924842f23d403b83e711c6108c10b878d2799085e46e88f105b60fbc03b875d090211e447986ad06ca10a432582170b6e16c436b9233074910a61b286ad00ee1d7487d88e10742478a211c3e700ee157c9e6441b875a4b72206c4091f450fd61098c94878b009400c801f00460f121f3c5c911c90f4e00c8091121a07cc14e43838df20fb41d08382878f23cc47083650dae0fb41d08828878b13b43f543c18426542a1d5c9b512de26cc9bf894e85db02fc3ae88f511de23cc47688e311b61ab41b286010ad61b5c433857a85a30b4449e82ed12710b4616885ff0bfa26d21b3c56527990bee1b382fb11e90e9647880770eba115447685cd0bf616ac310865c85f701dc17d88f10eba0b3c23c84a90b86172c2db88ed11e623bc2fd89190cc2237444f82f31162238c1b286ae86d317ec47642fb8902009417d4367859e236447a807706ce23cc1b0868511e10d8625c88b7114a22d445086510d5a0da403b875d08f24f3425491850cc2157c31085fb11da16bc483879521f6238c1b088e086cf01dc3ae82cf08f21a0447893cd09521e843c685b311c623dc1b388ee873f115422886ab0d6a1ab42cf89b286c30d841f683a1165d0d9e37a83f311910d0e3908db286631c846c640d5880e0352196c3ab15910c7e2298a34861b04ec2c9430b8522487a17ec37725690bde24c922081cf0afc07342f186ee39ba177c48926e50a6e24a953685270e941fa4229893248320f7c79f03dd08762358af6841f00ac1b3420d891a5272104c105276107fe2ea908283c71b7c9c241dd827a4d2a0edc16109e102fe05f88e2821f083c46e40dd932606d446a40d788020db41dd844681ab120423f834d080251fa05fc4db017e1d9447a40bf89b6105405f84e7017e136c18f841509461dda05fc0bf0a6e02fc26d89b501aa27040ed89990d76262c2e585b3125a447c4de836105c608344ab856b03c208a4400829b0ffd035605f85c5131502fe26d877b0836037405f841b03b6035408784a3043a26340f18e990d221bcc384932b0b8e248c4bd898311fe25fc4ae898506c2083435b80d70dba12bc18683ed0411043e06a84db0ef2115457289951362078c78386b7130e268c4dc85cb0dba12bc2b58929223e254c18581e10d46204c40c87bb10f21c4c2bd40d589b61de4361932b0b722b944ca890903c60bda05fc41b09b61de406a810f03b6077405f8ae50946263205fc4db0ef2120423c81e30662491405f86f3052607fc2d685b90c950a4e23c84a30b6617b20ffc621130e248c4bd898312fe257431c86b7095e0c3443f898483bb172c2e38986821f136c3bd810e81ab106c26d877b01aa043e26d80dd821e17144c040d583ba106c26d877908aa114c57289431236078c1f789a30dba03740ff89b10b821b0c494932b1efa0d8410582d71212257c0c9830d0742035421141ff89b61de44c385cb1252447c1b0820b12a6078435c41db88a2114c14940bf88264c3203bc0bf00ee076c09680190046034431880c8821f043c4e087831359043e3bc877b135102fe88f8077817e043c26d81ff12ee01dc22883d30eed043e26d81ff05fa02fc3bb810f081a1c243358754821f0bbc0ff81db025a02fc1f2810e85df076c09684db03fe0c7c17e8343017e1ddc03b832d021e0f9c1958325073e49141e082f105de104410982cd1fd2091a1e0c2fd065a369a1cfc481004a13a2087c1db025a136c0ff831f05fa0d0c05f8777021e19ac922410f88a20e7c3ba8961021e24721cfc45112c6043c48f432d88aa114c784832d1ef90d0e23f802302520cc409242fd928a1dd43b589c884071b8437e8011202d043e1cf810e83ff11442298a8b00ee1cd40ed8481004a07fc381820307ba0972101c12d0032008c06841ff80ee076c096801900461cbc36680d083bb128c47241db91aa076c24080bf03ba0d0c4bb41dd88a2136c03b81ff05fa415c05f83c5040625bc1e3892103c207741e043c78b96259a1e2c45109b601dc0ff82fd20ae1c4405f8777128e02fc26d807708a21c443bb800f0cee0f141e3896e878b18040f083c192620f6c4a441ff83fe136c38880bf0eee25d43b9896d0946259a0ffc4db00ee114482b8711090200940ff83db078907fe05f84db004a00641e389670b9608120edc8d508a2136c03b83c120ae076c1ed841b04fe07fa20dcc0d09b5)) (q (ReplayFast.packedGroup 6 0x108e00c8644883700647f844038032451a1fec0191f910fce00c86fe87df00648be43ed80323d5a1f3c0190909009e00c8026809f3f4402787c887a704d427843d18bb218121e3c5ef04190f161d68514877709ac3908b36875714047cf43a7881e3e8416643a5a1d609721cfd0d721650e76120941a87373f7c00e90952a390dae142951c86d317a41f043678dc619221b2c13f1cf50d868b380ae86bf00ac6c74357827e424a196c6950a150c8632190c686230504974430f861e0c443d7431d82c2124409a914a85f71b3c826418d8e42115a092c019016e00e40928db7031a42ac86d42df8eca1dac54b42d180a612348ad8005229907e61b781f924fd0a5600c8411043108b600c8b19194a1d5a10bc4f72141081627a8e0c840704ec7db84f083fb1f248f741e184be0f0c12c410f86b2106a06ec26b1d4503561388a22818f04ec4d240bf883240e203bc33f207500961a0834d088d007e0a7923a8033239400c84a30049006600f84db003202fc47188f100ee1dfc47986c116ea0ce43c34077803e136c00c88e311e21db447b401f804a006405f848108aa114c23c875d0f3a1e643c580d500ee168432381e106ca037418986cd021e23c447b890707e6007c212839903fa1c9435486f30e061cfc47088c7073a22c446d86af018d07f61a08c9925aa08e4a0481fd0b9d007e41b88c5107622c406a83f303c20d9403b80bf004a1e743ae86d70d0e1ac439f8625003d043e06e80d5017e00943ce80190409037601280bf0f1623dc0f080770b42035401280bf0f161e743ae83f3021e037410186fb11e2237c483836a821f07843ae821711be043c46388b1232d043e06a83f303c20d9403b85a1004a02fc3c5879d0eba23c448388e10e7e465c7c7868b115a0ea443e88db0b4a092c087421781aa0fcc0f0875d11be0d941cd8f8e83c3009405f879911e501de01280bf0f3223cc54688ef0dc601dc10b80d5004a02fc3c5875d08aa114c47b88df11b20fcc8cb9207116a0ea4275880511b60c54381824b0d52237436481e114b5085e01280bf0f3a11e42db84a8840b0da459280dc80ef009405f878b01aa1b8c366845508a60c4c354870300ee1bcc3ae8205115a231447b83fd0e7e439446e4205817e1b8c366845508a60c4c35480d506ca1d7422886d70d622ad447340c7818e23b2012c0252799080e47088f104960b6c46e4025804a136c05f8797078901de1f983ed12c9009600c807711c600944754077817e1b0403b41a987be3e4203bc07711d5037646d82e111e1035600c88e280ef006447180bf0f061dbc478820311ed00963c088f280470d041a68444803302fc22884531516006200fc45108a6187200cc8e700ee02fc0128019003e008c3cf879b15c102fe05f867f00ed02fe0d48205017e17d41d580c783fa0c8205fc20508f212a49e680d5017e157c1b380c703520bec00c829501ba0f6c048846f08a234fc76394e31b51037606e82fb0352031c06a80bf06ce0a542408451042e1b4430b8ec8842f035405f822d0f4e114c9e6855f09a6031c0d4821705f611fc22a84510032007c0118f7d099204a4060807111ce240c69f80f912150a562288e7081bb031c17d80d5017e0d9c2288e7105f6031c06a80bf06ce4f342af806f045a114c26981a905a2037419f833b06e2062423c801f01521144a8488f8845b081423c84a901aa02fc9e6855f06ce08b406381a906260bec240847f08aa114c36385bf0f1a1aa430b870f078601bc14a87c5075639d4168cecf1686391214ac4810c2e0e540aa8d7d052a0cb448b420588f2035405f84a9018e0bec240861b040a1e9c2df82d10529081606a80bf279a031c10b878d04090a562288ec881ab12040d480d5079e186c1dd802308fe0f4409487d5018e0bec14a88f506ae235473a8dad025e391214ac43b00ed035606a836700ed03560d4836d0626085c17d8455088a0d2406a82950da21b1c2d585ce81bb120428f8616818f085c46c88f50352085c1b4836d05f61204478924905be100c46d8b05079e467430b83ef0496289447083a711aa0374063850f11cd06a603b875d035223cc46f8af9063a085c46c88f105be236c92488df11ea0e8c12588e0836f06dc795431d8352085c102c8d911ea23c41b088f283530d7c0d48217004a006410284810c2e0bec18e83ab1d3d0c7610b81e08353085c0128019040a120430b839f07320bec1b48379035201dc3d0831d2066024475383a503c3236446f81e111d90e962408617074a0eae1f788f4874b11fc23c8543003e009400c80231d6623dc3f5852111ad0c7610b802500320814240861705f6024c168831c873f4f3436f821705f61154228845300ee1e343d08369190e01bc1cf86eb0d510e7e240847f1fad0da646c88f105c6238a1afc4790b7e12a21abc8f10bfe236a196c0250032007c01186290bf6244a190c45508a20c8218ec8db05db28945bf8aad248108b636f86e10f4d085e47a8077042e084c1f382fb090211fc22a80250032114c23c8023279a12a42b2822d0846170c2e586170f4e1b8420882ed06f65254085824701c20da4a28900524ba1d1451286a9065e1b5410380c3049604a4487832d1afa0f4a176c3e711ea11e425485b7045a170c2e5835706d2075417681f307561ad403b875d063a25c44ba89491e0a) (q (ReplayFast.packedGroup 6 0x2132433c401080a4be242bc50529f121360af8b4529ad20f67e78475071120de134826d144920a639088571629021e1369105010d206627e8d80902744dc25980ca8e731ce489c480584d241c404448018bd20a1c8a245018e6a0e4439744d78a02135a215c43508560d5235cc1351f4a001435c47698e4213f426988231086216c3b447a98e221ea23ffc5ef247e3f623fac02f14351fae0ab8be68c5704fc315440d881a44623ead3df01111eee03790071c811ee60a489ea8f6b524445c47a7858e4e8441a47a184ce09b46ce479f8d764da23cdcdb711451e5e244884c8eb31d6445945238a460e8a0ddc14103751afe01586be8a4718d4291919a81db03b4835478f89ca2de22bdc147252a15ea3c6d02f22891dce7de877301a11976021865c8f1309341f34389827e0e223c3d3d710b50e269488356824f05b41c481268f07057c9a8478181f241b23bfc5db28091df620c8f888eef13dc2a587210a2113be07c855309dd04a61ca81288eeb13dc3484773973203223b8d2fd1f550f064f38c6083730f040dc476b82b24da23b4c64b22f2145a340c04d027a106434090c88eb7466c3acc7df0a19115e08184568ea739ac09d8da28e0f53143a9870707cd1d5e7fa88ce8e9f133c5c94745aa263d7c52a473f850e1cfa384c71b0e111d06a898f5b0c5105862498161242a279c051473f828a50d239cc9e724291bfe39c86fe824f051409342d996be2e0c3b58b8685af52ec16b8b2305b10b5e53282d714891cc62f482830c351c961078fe0881b2a8c20694508e47127c76d471388f61ed2355c2690d550e7e099839e81bb0b3c06e461f8806187a101c08304051bae09d933887eb120c3754095a962025217dc6e505f50e9624183a4856f0d1415b42f385e60fd22c0c5810e610e8e03f8af4846700fc119413984d204e21aec3a306b9143603f850c856f0d3c15b463d88fa18f216cc2d914711c2609f926a8e070db410046d18da229d237fcb2115411bd637a8e131d0a056472846f583b637940ad8dd88dbb1b7450f46f3a0c2503ca65878115311bc62dc82de8dd71c3495645ab94ca16ac54946cd8d9a1bac3bf876d15311bae548876b15291b765108a13107a285216fcec505be533453346db9442443c50f46d796222c4c58746d5882608b2292cad30a4a2b5456e46d194e61d7c53b4129816e4a5409446cd94ca299c3b38a6a845f00fc11743b1949a29441d083ad1495081e0e68283040d0ebe209840f0c990ea636683af16ae0ea45b443af87620ebc5a546cd96362cac1d68b1c8d8f00e496946c5882647ca361c00b2191077638d81dd083a055ca4383b48d7f011c06346bd93be02a208fc7cf10c23fdc3e4884f0276057c248811f26691aee3f887ef0fc63c5491246b98012452a0a1c14306a91a3601981ca83bf45a4630411fa2d2077a075c03301d6047a219cf2103950c0e14884330605130e09f924b1eb6433a260c4c309821a3235bc4fd026a488a35ac259058e20d47e18f092011050e0199436812b0a241f0814301290e7e2468053073d09662f18fc3050e09620edc15f03b51ac609a90728d5f05ac18846ad848a4562355c13f25491a9e210855b033d1a9628385091f3d0e7e0ac839e8d47055c34fc489099e152c6304691827638421dcc31b07711a2e3a787450acd02e605c80b70a151a1e39d80d28d031fd4847432d865a1cca33bd18707cd180601f80cf291a1802339c15501a1198e00d812285833bec7bb8e5c839f02dc167808d00860a2c19582c1039e1624901421984ea09b403740e3826a038a057c219015d115e195814f171d0b061c891e1253908be0e681cb816e009a078c1cd08f103be195803f039a17bc13f905315864a640e583870582115c790822f01be03bc0784661a3c2116a32ec1cd071e497470580268cb71394539464b89fa4e8a324c283220d005600a92508bff179c2ff46458986130443b4259803a0962321c261011118ee71c8f771d55045608a91a0814f09f405346399a6a44f47594397a9860d869ee8e5284631274118824106c1029e97391130566007418180ab014e10dc7cb816b072d18de9e388348c633fd42884629827e510a06ec0d501b90e1625c83848c3f126c20d85ef074918762e191c88c2b17bc77546118d0247221f0c2890bd23cdc1f0426384ce098c512460f89ea0f9a300d3af235917fe28183e68bfb112c2da8a5c8bf7117ca3845ed828e37722e9cdc5227a33c214bc2970c3d143e2878d148b9f141489645cd827a4b122e4d19f1b3d0d261a481fe8b6b13a464d841d00dd16b689e8e168b571d9454a427184e21c8409e92808b2b13d40e24593899e266a074c0e90255162e71c90071d4515f62628391213d15ee092827a8af317bc273c49b07de139a2b5cd47144914e6390803d0be2117425f8573208a51c229bc4f7235e50ba290cd4700dd147e3908fea88c31b6c36e84608a1f401c6a444ed897e51c2275c5e91ea513a620c911c84b30b1c12c44e7893648c47a783e689b704f48c544d3810246f225cc49b07dd0aee15d8aef060912be1f9850a890b36dc278401980322d6a240c0190b2911fe00c863688f3006486d445780321a9a10cc019043103be00c80ee8423006410840df8032037a22ac0191ea9114e00c906488a300647a14449803214e2214c0190d7d) (ReplayFast.packedGroup 6 0x40f2093c46900fe489c10e913d2a2e15cc3678583097e515c268863b0cae0aa489e80370926014c34984f7099e1cf40b0852710d221bc7fa885914fe32ec5f98bf51b0628940809295024d1a4e01b8061092601fc5f78bf10ba60404133871727f636d444684f509fa21846c08519072605b4a0a463b892601fc6e68dc904ce13dc6da44d19b5636b44f785db14910ede6cc8d9f076e33a4232ce0721790ede6cf854b09ee124c03f821d097e44f4a8b8da117423692155c0510ac253d424a829b26060aac1db802f08ca298c64d9525005e044c037826f27ba3912232c90d005e350ca928c9a876f158424a930329ea124c1d1802b076e0aa485e80db0fae2dec136907f27ba530c71e43b78ac21254981846905363a7c64d85570e2e0eda1d1cd2f11fe34dc01488f7146d0aae24a856126060a6ca7a82ab0746298c2b0849505364c0c2348c9b13de155c1dbc4a517020fcc7cd872f0d9611621d1c49319d633cc67b85db04ce432c4438f1510a20e8c8cd863509ea471a155c4950ac24c0c14d94f51b3233a46d08da5217a1f5c44493fb010b15cc657405188ca02142308051076e18ec38f82ab0a9613dc0178113260a2ce40eb91f9108603cc349926e8557152c27b8683092601fc5df84cf09a2356439e87410a4e352443482910556291a38fc02f1aa632d4089841f04de1c7a31dceab1a6613dc2a5802b03ae47e459c8eb102ae03cc30ec5652175014634193e50c3a014431d854b09ee00bc03f811303ae47448fc8b390d26176c0ab80f31dee15940e0463b88ee3552028c02f09263bbc6a985db04e6036ca92829f1de60144a038279083d18767568eab1a6631cc27b854b008e00ac18e83890c39133631d84cd1a651c7e5e48e508c3b38e45e48ea2810b11941678b330109168e7e593fa810b1a0c23484ad0a924fa4020845b25d612a49ec93e50b4600ac5368a71099e256c3e487bd1fc202148808261027e087c66b841e8b470104234845b097e200c2b992ff00fe168c30e802f0e3e12fc249807f0ca62f1c6ad84cf0e8210a4512885b0afa038c867471f808211a422d880325fe1c7c26782fe8e3f12fc249807f1ab62f0c2ed87172412475c20f857d266d187669a830f1a6d168e029849300fe358c69d8d5f0bb609cc27b84cf261e212c443884310d24bba271c7ab218e1eb2187c5db061d1336015826e88cb119426693e509a2138c27b8cef0a03075c6e144e3994e36f2268c67d0aca4f647a8827d0c3a43e2266d30108cb11949f2846119de36fc03f85db23a236f2232d3e5008201fc230868308d2200c25693d908b616442a484bf08ca13dc26684f7260a075c42193951b991336249807f19e62e8467b4465892601fc6e28dc90bb61c5c3298b8523ae140440c44618d064fa21dbc27d076d03a690980e90a850c3e38b8a4880a325f43e88833111e09cc09f872100a218248c89254855b50e427842ab9792038a137c49300fe13f409a94c31dae1f2478a88230c5a2342089c02f00fe544c3e48053061e1f3c43087cd1f26210478a826f027e124c468933308ca019c84b806505560ab423084cd09a2138c2d1822724c214643d884fb0e3d0276023849312fa1f2478a809d0f9a3e4c42082730bb600bc03f909128464e5c8e0811303b21eca48bc7210d62019248ac5e904fa4bec89d90b692273994487ca631ce1243665188b2921734fc0438d5492133a1c0438e70920f189c233490584e641b2481ce61146e39a2480ce9b010e3ab247fcd2f010e34da47ec02d008e089489048fb82b227fa40dd19f1d391bb63418239006a44442378f2d18f612b402c855f03fe206c376932a91f311a494243ed8a0a0fb247bc573100523d63cc84091ff523ce8cf8dbc91e343146e448ef81be042a475c15f11d523b6a2090d911d705646c048e78f7a522c67740e9a32603a2250d19f1b550bfe5bc84a116ed0abe6df8d7f0bb645ea0a1c1cd04ee413c17f82b1055e050a17fc1cd04ee0bfa472cd251d0e1b9c73248e39af6298c6bc48e19b52298c6ce48df89fe176c3cb47398aa21ce214bc58f052d23760ab94468cf719ec8e448db80de1c6c64d48d98d1e1a6c2cf91d291af48d491648d580a6385a463c4c1118d234e544864f14ad187e0e682810c3d1ae60ac86b8919f19143d84145886e09e40a248c9a65a0712462c6cf0901230e02090ec8a473c5429146c38d8607a2073c1cd01ce09fc1918166916f098416e827b025a423a0f3c04503cd1c7e38f88768cdb14141f3421b82d60c448858141072611ec10d42098152004c104420785063e8c5519119040e29f420490fc8853213c21446238cda3c0a17fd3bd20ea47fc17f442989ee188c8b64327807e2a8c1038327085122d615c9200852b1b8414a43ab8bfe13ac1d583ec916305648a991768f1f2e0c3c78aaa915f4cc444348ada60a133c5a748a582d642d2451c64b0a41228664d871713de04d4722489f827a04dc278488187de4782438c15710e11f8e83f87e326f6476a386c5e928951a26385870c82ef032c9ba8f4102ed166e94a90b885eb09f42f480430b362a8c34482f5214905160a2935a886303f42184603a70e180a43fc275107921f639d8ff2871309d41c4487b808a1da243cd0a91be51c3638683e690231954a7882a91122204482c4871872a4f52426c13d0a9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x321469f820f0056530c30c445984ea1c92155c09903223dc415544578926148a094c699025104960a3812482035264080442f805e54921dbd4991229086ea5b821a8747122465b4337859e2dea198c4830e250c3e33386b483a3074489d430b892e46c215bc33d056d077609e81dc842f122410b43078b023cea156c113013a0ab4137849517da2fac67790bd0fbe3ddc6bf84fd0a1a36fc33a858f24ba161a156c11308c236a2155c09d04df08fc95b41fd88d6489c6568103003601e422b81f7106e28a20f8c2191fc1037e1f9872e80bf037c02f416f8aca110c34284e3280d058627b854b0711044e7b1809c81d705040df40e982de1414074409d80a205b404e8e6501d6243473840eb82c205b402880a3013a399474280eb09ee01fc69291d10226075c2ec8e7b06163a2a075c1610cea11bc12185d501d505860b68051013a3994017890900a2028c0b6809d09263994742854b09ee00bc0f88e8704e6349402380db07120c7414f81611cf507c604e846f04865004075c051014611bc34184ad0ace090c5ce93ef059e2ccc0b6809d1cca00bc2498e8500664564796842f008a0c14183829f081e1024130812b09e2076c09a8f16813b4c0402880a302da09bc01780eb013a07c415581fd14c639d2155c90d1ce5027604e84f70a960aac694811323f228940ab937703b50aae2a584f704e6176c249807f00a6133c9ca93970082210c43488871006119c293857325d902762498e8d1a4e09cc089809d01b6107c278829f250d03ae0178621244e087415680eb0556243473a42ab897e130c2b9807f0bb628dc599806f189615f4987820310b6433a075c21d25d6489c2c1803708d20b3c341952104863cb459984ad01d6175415542ad843a4bac9138583006e11a43108e8d18b2316c0438e730d0654841218f2d095a03ac155d15923c201642b38f690e9207fc47a830484df09bc9808e6884df399c2ed854b09ee3114623849300fe4e549cb91d110d2216c68f8cb706ae489c10e81db0afa398a0b6c0511b1e01440b693011b2505b602880a302da339c6c881fd80fe38fa0b6cd910a9613dc5ed8bdd092601fc89e9227043a364c25f85db272a4e5c524886910b60cc465b90cf02ae076c096932d1fb5058694384f081470144051816102da39940fe826f121e3492137c16d1cca07f42378495201619d462b8c531ce23a2c15486570bd20fbc3a2831f07ce39ec7cf828723c907f61678b3318ae04020b6ce65005e2424732816d1d0e00bc692897d2a4a1f24745855f03f9059607d80f7066e1fb4806816483fb125403f93b5115105b61678b330d0611bc12193ef095a50042af8e87005e09cc2ed8e8b0ca61c5c7e3812d026a12148ac4161814601446c74101892a449c2f483ef063e3e7a051c49511f20144051816102da04020f8cd29010e34820b6c29b02da07c40178113144a09bc15641f1805e54944be87c900fe0274089939709e2165405d416d805e34a4a928d2c8203058414d8469092a39b47348d1f0ca61c5c0158087020239820b0c29b092a489c10e913d0ae65484481802f02c20aa4305913482c300bc5998c4b1cea326c2ed82730ca61c5c7e392090406049e2be806e8147125402888f91b120a6c6cb80a319ce11a424a8d930dce194c38b8d8b02031a0c5c283f30e5e491c2c8845881472f6c5ee8495244e08742c1888080a3014409381f1014605841548101121a124c6998eab18e631c4023802b01b60c7448094d3055638e2080c2a908de545c31d8eab18e631c475887391c7200cc5f3816d020105866ce81fd2a2e515c6de8dc30e7a195c27b8beb17da0aa42499505099e05842938d7f10de226c42c8635197636fc1558db28147014409381f1166636a40518e9b1a7e3b1c023802f063a152c24984cf260a0edc38f40a39b52028c74d42ab8cea1cfa051d5171936155c76384f70e7a1d040378ec71916124c03f8053099e149c434886b10e64e5442588450fbe3b2423386750c5a1cfca8480a283e3049c28d82ab03e20e8c18744cd9f3e3cea1d1c90d09990c3e0fe8d9c8557049c02881f11b5234fc0158f7704de39020f8c4950ac207c20feca6319dd049e02882ab024e07f4187890d0aa24c0415484930746011c01580db063a098413682691e1e38f402081c504ae31e499688028aa30aa42498d350056036c04382611d6617a42c68f3a861f0aa42349227043a545c2b986cf0b0628dc31d913d006e018431c8c7918ee3aec39c81011c7a05b42cd41fd80a20aac0938b33061e1544349930100a613dc017807f03fa0c7438fc54b09ee01fc8e8811323f2176c0378157273e39120fecd43272e07f2349cd41191e00bc089806f04de010472188c9100515462348e9d1a5e31b427b854b008e00ac18e8e370082200c22d92ff0afa3a7c1c4806e861f01fc913821d227a545c25f8c9b061e1a4c3a0806f09ee326c39e8551092601fc267852710d23fd49ca90cf0a22324c46488a08d2700bc6478ecf0bb609cc329871724123f1c03781350afa390a187ce9d1d3e152c187463b85d61f2478a8f47008a32b21dbc4f71086211c83f886d2a26149c037873b0e7a326c2b286790e564f12093c3b7024e18ec98080530d263d1c46084f7260a1d64679469394c633c231dd3011b560edc0938ceb00fe38fc6d644d18aca) (ReplayFast.packedGroup 6 0x4aa13bcf6300c2016404c805101f2188413b82a908d2274451d92571e820b3213bc11300b203e424994c111c601446cc802d288236ac2828469053607142fe412b84ee1482089c05900a2124c6418113025639c21a4c4210a6d08e633f942a846b19fc2b3855914dd04ae154860b01b5016629183490b0e184402c931b1aa9016604c805100b204ac29183490b0e18442ed8239027615647528d15007e097485285d71a91010e1c781cd00860b3c046936d24ba197411a8589003623bc8f082328c233d8c1a445d78ae634f22c3c58700b114de07c855929c9097613c838d038a052424191b304ba005c29b434980b20d242c3cc83025514de13c80b7038a4a1c1c88149071a120c28382b11bfa4ba412e83532375148e0308349059e110e1fc8236869301640958349088604ec29186831a6600bc8ed87cf10c235543868711263a354c5df81008a470b3c046846921c22f1c020880308b6160c25f91e129fe12f46ad445f8cfa1c32221c059010601443108683048611bc2ea80948693016409585db06923a9422f8d3323de10bc3e48d151ab2290c2218d5288bf016409585db1d4a15641a48683059e0234234845923de09cc21787c90f9e290c430804108b612fc348947109ea117c0e283ed284a107a22fcd170536347222cc46917660104401845b0b0612fc8f094ff097a34d2221c4950a0a4d221a4c5f500b2020c02886210d06090c21988d9012b1a0c23784ad04860b3c1fc9159012a0d22219c2cf07f2110a0a1cccd102504ae02c808300a2026404e812b02864c6c743414380a204ac04c80590286020c04e8c5518a207549fa84591cf5050e09580590106026404e8051028508de11b843282870b3c5998c5702863492095c0590227020c04c811280b34ac422f812b00b24c6c6ce42f58a0e142494691e480b3016417a845f025600b45f680f9020251046de445fa60204aa17ad2b10b0e04ac881812b01320bd40b6412ba56204aa13bc721027a156401691490f7e3fd4138845f0a3104ae09582771ec636fa1a1c59d20ed09de02880590a461a0c09582390bae124c07c85590a1a35fc2ed807f23a236f494d84930a1a35fc05b8db3027a15440ab92f91fc60d0c01f8277039a49f480983950a6e0cbc060855f0e6e2af22ebc5230b0f01446c74581839e4d741a983410215017e02f81ca8a473d8c095c09900b2124c04e80f90ab214342918bf51b7e2fcc6c1804108d202dc22e845b0b064cb42be91e1144a04f48ba85511b8a055c24a812b0e160f9a2a8d1531f7114de1a18db31b861cd4329841d157e496c5b745238132176c2498059013a03e42ac850d008e018403f86210a4636746bf88e7005a21049879397240a4aec6de84f50996055c24a92f91152151c2af91928a47124c02c8099013a03e42ac850d008201ec234880308b615cc2918537005a4524a2092bb0f7e055c44493fb0aa202dc2be81491fc62fc22a8c8ed0536361a29bcbe10afa35e2291c0411006160c2b984690132027407c85590a4600b48a494410f7e222413893fb083e0a6c05d45238082116c5f08d9b0b92478409e8721092a0fcc56688c3155d143609988b089a727644e884a313a910ce341846f0baa050a1f6cebf017507fe24a83ec80b30144249807f0c4201641468f6319de363c37691251b7a36fc0af84cf0bb646a20a1c237007e09dc0e6936d028649f4827843280b3014431092b10d06134c6778beb17da00cc23782431e5a12b402c81ff012b45645ce8033012a0ac491d8305231e1acc433867289a70264958809d00a2124c310804100f611a4401845b25fe13142218cf30bb62e9484f84bd08ee33c225ec49507dd11de03f8536888711a4020845b098a200c2c185910d0654841218f2d27de12b424a8079173a175402c805716b212f42b3915903fe1d247b48e8308863fea232d0c319c9110e2048304829b519432540a389a61f5c8e240959d824562028c095029a064404c808300a2028c31082aa881b43cc867414d8146064404c809501064c6c0284095814602643108095029a0aae01f858f081905360518191013205340b6409581464c6c051867d0322026404a816c81cb545c23786750b1e08fc942901d0bae3ce486f40a39ee20aac05181910132044c2218d551dde03942328ec881cb064404c8113088636fc1558d550056003c0518eef00a2124c27b854b04724f3c0728a250e123bda221c1910132014408982ab0146124c221852308ce011c015808709ee152c18e83890aa211dc286455183e244140374477855209b406d4087810e3b1a221c1910132014408982ab0146124c11c8683279e148c221802b01ca1cd423b84f70a960e249f980ba88ef107c9f58ef28887028c23b8d5281cb110c308830504c20392291c1910132176c08982ab014601fc6de91d119dd143694d8e4088cf119c69f44e38bd23b92051cf7101450e5e15485db0caa18d43038a9f05d247dc7d686d8855b19d4107c58f0c9106f62ed86328147064404c82ad041e044c05182ab072e19d42c784e3005606f410f91d30909138e5df84858cea12542f48283241e161c18f8306872f064404c82ad041e0aa408980a30556124c23390bd0056036c3eb821504da41fc1cb44679aaa176c32a8b351f9e087ca47420f8556064404c80a302260ab40ea84611912)) (q (ReplayFast.packedGroup 6 0x144194806b00b2348484c814709e2054c037812d092601fc2ed8e7108d621eca33432980a2021c02c8099013a3d8c738431788de23ea172c14721310a66282849505324592157c55f08950a6612883e6842b47346a0414d9e421a32094c55f2059027e23791f0810f027c33a8129260e021c035814d092a49a45de8bbf0755053671a93271a9221346a94129813e0164310809905560534043809f26021564154809908de04a4a828f470fb621b42f481df1b7a125480583e71b86141410a41df82be4e0a094c059010e027c980813b03be04a42f4831f29ee1f2459482eb04c2529c5b98c73060d077e09d855902be535ca7f81df0fb63fdc8b4412982523aaa10acd7f08424a7a0efc49302be0f04a6b414d810e027c980806b19de34cc09d8129a20a1fd204fc08700d6124c04f8129029a355484c812d028e054c7298a2502b213f42ac879e829b04a404f808700d620440a69099028e054c725815909fa1d6a0a6c03924ee3522094c09f010e0aa4035855902520534955909908d609840a988c328ce289403c80450832087c1728f46829b01ac2ac8129178e2f1401c84691006160c2f891e11a8e12f4512884d1ab504a632a812925564264913821d08d609840968573097e519c77680450fae3d1a094c8110bb6124c01c8469100617c42c88583097e13148618d4717722eec68986a9028e04a204fc087013e01ac02c814d0532077c6df8811100e36ca0efc05900d6021c04f814d053200fc2ac81df039a201c1548215144a2ca420c87c9253e3c547298f47008a072a14cc46719dd053602c806b010e027c14c814d1b7e2434756414d88de0aa432a87a1102205346d994f7110e2024792940305ce15cc6e1821f0cfe17442d082af27de071214cccef1a6600bc485409f9ec6027a0efc26d029b4414594409f813e1564035814d03be489c2c1821d098a131c25f855900d6014404c827705322fcc5fa909f097a467c2e94299a9fe0a640ac936122fe466a14ccc3b187a396425e909e84ef02dc0a4838d236627b41a9834d1bf9077e0a68337144a106442682a911662e243eb865720fe2ca42e9829b1b990536913821d097e15cc24985db2186077c9138573146e0874262814d1af22f5c5ec8267213e3c9425e88871b02214422b41df866e2aca0a6c1c509ea1d6204fc05900a21564020806b092611a4401845b0ae612fc04f814d03be33cc69b8d1904ca1ae20efc4930bb628dc232414d838a141411a93ee813f0cdc14e809f19da28dc512409f883220444268a271ab60a6c225408780d60164043809f260e4c9c69f409f810e01ac02c84930ab2027c69f8ec92132176c0a381531c820534037412b899e1d2418b409f80b204ac84c9227043a11ac0a38153097e13147b7946700de01e40228b590b62170419480790ab2016424985bd195629c424a86270c4a027c3eb87db1fea21b4a388e45271a3b3a095c55900d601642498d430bb651ac688900d10b6228a043c08700b20444035812b17ca36a467585e5094104ae04380590c420264155805909264c0474d802f23b61f242f48f151e2622ac720812b1d8e05b624a866c82571f3c7fb87c9109e04ec2ac815f03be53fa043c55900b204440358493010e36b45f28da919d6176c913821d097e13148618d7b0256125428288c48257016424984771b55021e02c808702da3d8c095416d80b215640438f631d924a6c10c806f1652263c43f4113892a2312043c55900b2044c23480870255044e02c811302da04ae764812b1c8105b6020845d08b612fc26294ff02da12f413b82d11c8909de08885db1d4a30c484f416d9d9e390c095c5db1d49044e2ac80590226021e76480531d3647bc3e488411e2a10bc64d802f0276124c063914b010e055c24a85050abe3dd404f853f00de132c483887e822704ec088804108ba116c2b986cf097e1314a7f8113092a141424081c51926049e69e806e822715cc0888ecf191e34f4093406b8226016431080990556014403580590256244a089c05100d601640958e71217a1f5c44481131b1e018474388e529e24b1c73d412b82564c1c7b1816d217a1f5c444812b00d601445318e6929e2351c731416d82564c1c028805900d639d40b68e610bb604ac023849300fe47b4963806f09e2227c3b4416d80a20164035812b007a23dc2ed8c4b0222351c03780d50e421824446886108d2200c22d8583097e47843bb84bd1ce504ae035811301323d8c0b6406b892604ac0358277217a1f6c7fb85230ad60a6407c94c10b9a15422b5c52304ee42f43ed8ff701f223f4035812b0b9a38d475145238ad609dc85e87dd101e0aa4035812b01f2124ca6092c723da148a2b5c27701f223f4035812b09263ab440894c10b1509de13b806b825603e4089805911c236a485e87d90fb63e4c7fb806b0b9a087c9b68db28aa338d43638e4a8a47392ca778e5284ef04ac07c8059092615642868e41200e01bc09e91750aa253ec763412b82564c1c13b4521892a173a095cf6304ee00f407c812b217a1f5c3ec87db11123e4c7fb880300d615cc2e688b71e4a15aa095c03d08d2116c26288030b061b3c02c811101f201442498099298204ac6498e450af612f4354412b81f2124ca60803d08d2116c26288030b061b3c02c8111025638dc636881b252a1254240412b80b2) (ReplayFast.packedGroup 6 0x15cc0a984c50186519c037807916b2170455381cb02ee3b547688721250221a40ef41cb897a157c5cb91710b6a236c5b1417788d6125c78d82332a3504ae7e59198818f010c2ac806b018e34fc07c812b1d8e12448ba850d027a1eea095c0511d9634fc0e78e9b00a23b2c335802d00a204ac76540c78ab2072c6a180c704e23b3a063cd4301f2014476a8c93007a156408884b91d9a391405b816d028e477c06381768397156402883f7039635141388ed083970fdc2ac8111013211a481a85f100a6159c25f81cb1a8e01bc09e94712302216ca958e42839711a42f8803d1006160c2c8866b039615ec01181e287ef00f42ac805107ee351407c8ecd1c8e05b4282814722ca094404b43f791264b242da844b11b642220e7d2c70c3d010e03580431b52014498c8dae80d701ac02181ce8783454c8d041cfa55e01440de8d4b1b8106f68dc843280d74ac4035804319e603e40288dcb0ab23b346c18403233e3712035d2b10ab201ac021809919de03e40de8dbd092245d4286813d1afe09746d941bd80a237048548cef00a237043388d9d005a04aa035d2b100d502560208469012901ee390871707d901ae0358043039e19c403d804108d2200c22d86cf037901ae021806b011b467c678406b8ab2010c0e780f900d602342c0919f1d9a3602046c671092e1724016808c80d7010c0208f63100617242b991a7005a156420f806b1e51073e85f805119ea03e45fd855907820fdc246850d1b0a14147ba81cf02ae217c6d143f78082014467a80f90ab20f046dc8721027a11a414d845b1b9e12fc20e936287834ac415dc55900a2371c67a827182be51ba095c49b011b1854794406b84e21efa021c043011a3b24021808d00a23b54035821d097e53fc76782d108063912046c04300a201ac1fc808d215246e415d408d88663bd2035c04300d602346418d55178a2f1c234804109720256401952908b502368cf8c831ab501ae0288c831ac1010e168806b07f2023402180951c8242a415d406b8086025404682d11c8234540358af2811b010c04a812b05a246e4618821d097e489c367808d092e131410190290ab253fc1f38e4309ea140c930859d04e638da095c2d1025508ce33785668257010c04a8233215204aa119cc831a2104ae23486710082023422e845b097e1b3ca7f812b037b160c2bc412b9c76443468b4043812a01440218e551d9601441e08d571982453401782371d5d010e7b18043043a12fc02884331c8e080c750855909fa0fda021c04300a2391c1e08d44808704ac0418051037a08cc8ee8bcd008508ce2ac80830f921f343e78f131f26218422187e1287a4d8407980b1097e08ca221c05125ee346a095c0510256110c08f84388887014409587cf10c201040288559027611a414d845b097e4d848cc8e5e887301446ae8e5b078303e42ac87e0872f0e2420f43299f1a022204ec0511906357204ac09d012a0ca47b18443092e02dc2ac929b00de08641c48b2909ea13dc3e887c90f9e3b1c4198f151fee077464d855f0e96509c2a14329812a02741fc832905763a6ca81813b0ab247bc3e788611fee1f244278f150fa220cc6428c89016e01440ef91a11d8e055c2828f7500de0e2443f8d3d03ba51c427d865f0aea191444e42bb8ce211bc1218f2f28020aec8ac4329843a489c2b991b90132156409d8d3d00de072e263858304ed025604e83f900a202547b182371d95025604e805103963b2c66280830129072e0289227043a15cc25f84331d4209cc2ac813b1a7a1a442ca806e813b02740e59319190634fa0e5c051013a320c6a2409d813a42a40e542a98276116c25284bf29fe4664a3883ec839701440e58c831aad072e2c081bd80a2156409d8c831a9e09d469e8b290ae61f3c921886109d9031e2f591e0813b02743388497016e04ec0de8c831a6600bc13991ef091a014c3ea87d10f921f3c063815710663c547fb8d531fc64be478f850502920e0414f8d490e4207741da8d59082a157c3a58669203106f609d85590ce2010404684691006116c81a8573097e34f4a7f81bd039621943e991ef08b1072e234804108b612fc40191990a320fb4388857d0dbe1b8421c8bd0837b04ec2ac80f923ba1f3c7fb8861033a144c8cc815709ea3dd41f6409d80a206f409587cf10c211a40288559013906f6757910d1aad027609d80990082116c25f94ff04ba0272095d1ef23ba34e204ed19928e202ec20f829b1dbd021e7ad8b2880d703e448240599e1605b2028c05900723cd402c8329010e01ac028849300fe027484c9279028e13c427e812b1d0e4e4c73d412b810e014402c9099028e13c427e92ab04c20ca4249807f244e08742358573098a3dbca33807900ae2d646da846b244e170455385b1010e014404c8c5d18be427c2de8245097a3a340c3856703b604aa04ec2a9092601fc5d78bb11a5234946a38d2329e2221c78a8851037a168404e899709e102766a38039028e02dc73f912b1e8e4784022856f0ae101660438099013a016431082ab00a2021c1948099013a072c27883c10c1604d48828088839701440438329013202740e6803f2536072c022839707833d8c6c74397892601fc3058f470fae1f7483f8889101e226c044813f28a60e5c2ed901a8653021c035805900a23484019832907823cd473a43c1810e))) (q (q (ReplayFast.packedGroup 6 0x2fc1198efa817f01442ac80890f9e3fdc430902702be51c425f821d1de102c600b80230086014407985590162030c6e58a2528a620dc05f8b28818702dc2ac80f301fe20dc3758b2906521f3c0ab8ff71fc6068c0618419043a3b7a07fc5591b7204f40e780bd897e08746e040b1802e008c02180510162026e04d8dca8163156400b80230086014441b8b2904661f3c20f8ff708321bac0d1409b9b721e0c6e34017a592005a03dc4bf0439005e03d8023002e014404d8043016202f4168855900a2397468d94e701f245d472f89d50abe396a05ec55900a2372c6c28cf502b203e48ba848101fe2752058c55900a2010c0118017013602c408782d11cba02f4a73805f1cbe395424a855f2a35043e0288dcb1b0a05648cf8a03090203fe6e3855f1b9d02c603d8023002e014404d8043059e02640ab8187074e02c416880bd9cba09b43ea40b180660e640288bfb17f2372c6c2848109fa1234029839f1b9e045405183810c9e157c05885d91512407c12d87471b824784578409b826604ec6c2407b80f6005c0118043013202f492b92bd0ab2014407f809b1cba36140e58d1a81ff052408740bd80f6005c011805101fe02f4061821d02ee0c5c72a409b82b204b428d80f3059e280c0c2855f082a0efc1ea81ef036e4a8c4fd89f514120fac20386f90526026c5054185940627f42af84211b9e1f8472f417780f603fc05e812d01e615640ab83c0817b005c011804300a202f40a48559021d05260ac813313b9043e72e8d850276539c4f4855f1cbd02f600b83990046010c0288099030a0fac20984050816156428d80bd0842234c2af8dcf05a2397a05eca5314d61bec465409b905e1d0a03dc0170732008c02182cf00a202640c3805f0ab201ec92b8f4114060b342b389f70eba0a940a48a0b0c9e27ec08789f505a60b544fe82fd140901ee02880230ab2005c02f80f300f604b4061819d043a026c02880230ab2005c02f8099030e010c50180bd0acd026e3f78f150fe241fc050809b0922000472d94c31b8d02f602880bd13ea0b4c4fe841d1ca902f61ea83c907be27f44fd8a0907f24b8c1c140b382760ca203dc10701fe01440118559002e017c04c818700860b3c4ee8a03061a01ec2b380b3017a0e1c125825328a227d477082670ea502f63ae810701fe00cc1cc89fb0c9e282c86382950f2a02f41f240b38132061c02f875d00f60e644fb82a501661d4c13389f5021e27ec3278a0b02931e543c889fd05b62812087d0fb07860f2c1de8a0b13f228244fe810f236e47f2059c27f202a51e41c381331881005e0a480b70046010c1678099016607141c6848325d205dc80f825f04ee005c89b4177881e3b0c1a782cc829b02dc0a4914f23660e3413b92e90d36074c80f840f029902cea1c809902ee495c0a48ccd016505dea1c8177013211ac11a849282ef008ca1c80c180a2467c778407b9b9604bc72e405f82b2057c72d402380860b3c04c817700be01ec1c282cf0896157c3a5866f0046219c8088445067a0db41bc87a5018212e45cb40c1859e412c3008337053a1bfa03dc04302ee01ec02f8893040a100c25c873509d203e40308f6d139e030492b905d0762289405d855d0cb241e203dc05f02ee010c1678099080601ec1c2c497089601dc580874b0abe24442a0407b9a96017c0bb851b00860e14274873514d21564530866b14ca01ec32c871b144901ee03d8d62840b017c0bb8043070a13a410243858cde157c1c242058806066e0aa8d7d13c5017e98c805e82631234a60405f808605dc24d841f083212841d280f900c2125c04c805f0502106c10284f502b204c422c819a80bf00e424b80b7028e025c20d881324ae3d0466683c700bd128698c804302ee126c20f8419074a14dc6de449b9c920e9698c8d4b233e354a140c281039a3fe420d8147074911de594811f083d05de9648176840b38e48d38e5082ef4c640bb820508ee50e41688c831a2911de102813b02ee11dc6aa91751ddd11de1028043027609b4044811f02ee08366418d52840b010c2ac84971b7e23cc2f7866b041a034c8998dc30e76233421087170cb21e120bbc5590086126c10e84bf08ee04ec0bb820505a2087425f8c3b187a383407784f51c7a0994930420584da081434844778936087426384bf244e15640bb84770cd6160c2508bd70af112869b0952b10b511de2ac88eb08ee4d848da885a82ef100c0bb449b8086128424d84a488db04ec23644a5894a0b4472944a5892e539c252866f05a2395a252c13b0bde09b426a80888943010c24d846f11e635fc6df8159090248ac6e1449ba87219ac04c8033092e050e0a4838d02864ba2249c14900664fbc3cd8f74890304cca3e885d0d4d0ebe04c81870dea2774479812f1a2a538c7284143829202dc2f781c5075e050a23bd19f1b0111b604c86f50fa9119e07c8ecc88cb3fd439085fb250111760ac84fd0ed6116624686ba88af289c5158adf1461110e325885d0ed510760ac8a03025a10541ea87a3254627d416a8a0487f30f7c1ed8a09021e27e21fbca0513e60b8c4fe43c7849e4d4a138c66f078d08ce08f8b2883bf157483c41cf88324e620e5c26d0f01031e028919f1b8d01ae23692270b0647842f8404380d6014402180c70396352c76541cba556098484c812d0ab20144913821d08d6) (ReplayFast.packedGroup 6 0x1cec33580d2813b125c00b8671013a4fa46de409d8922152c27b88bb099e211c436887d0a4d01ee33893e8804719ac1154017802e4c0403d401780a2005c0118e8880f7014400b802318c6319404c8e8908d201ec695809d1b2a17c455c86cf0b06025425e8e8f0af6152c27b81db23f1027602880170046318c7448c65012a01ec6958f631cd63a4c4be87c910824c1425e8e8e80f7014400b80230142365495590991d1208742348e9300f619fc04e40a1802e01440118e931d123d8c73584331cee099c10e84bf244e15cc6318c65005e49c43e887c9111e435474b829b1d1e130c41f8e810afa13c204ece970352548a03dc01700a2008c02984bf00fe12a425684950a923a3c97584f7099e22ec10b82ff108617dc3184023a632008a021d53109e1008e24b801718ae314c03d8667083613d4011828909d647d41f983ab1f3e3a14283854b03b643a2011c07b002e352c69280471b1e008c73880430c1644547324023892e01ec20d8667002e314c62b91270e1a3d742b686c9252a15e401184f080f7005c6a58d250bde125c335809d114e39c403d8e65044a00b4405409d802e3a1c6a58d250bde363c04e8e711f561f2433589da813b005c6a58d250cd63a1c2f784972152399426a897c8137507c3e440438132125c20d85ef0cce48c400b8283039a1cc412b82f506d21c4427886650085023624b807ba58e0a02021c4fd002e363c09a8d251d1600ac5004023802e54447424017802e4c04021802300f602c40288d5701f204c203dc017264e008c02180511caa0b446e04043802e3b7402180171a96125c33385e3013201ec01c83e709720c7c5c684eb0bc6125c33392311f3d01ee00b84970bc6199c021809b0c2e023429986470a62140c78e85b30b4e01ea04dc0170086125c33385e3011a14cc32380978b5e3c72046c497083501ee03d80430abe008c046407b8e5a01ea046d0e302aa35f44f24043802e537c00b9301002e3b742b380231a96010c0aa83ae8087005ca748261008501ee33385e3294a139a02fc4af07cd010e011846d11e5008e00b838b0086005c290802300be0aec8cf809c80bf005c02185210086005c0118051299e489c10e85850b2e031c05b848d00a6467c6688ccf1d6a478409d802f10e2452a021c01703fe0304011c0230716005a011c023002e178c24b83e709ea114402f813d227a010c03d85e3092e199c918845119062f0433b91331e961f24321407b802e11442f1849707ce13d402f8023027a44f402185590cce48c46788bef0cee185c38891330f7a216c794851900524332021c01722ea010c046405f802e11442f1849707ce13d4011919f027a1564479805f1d8e1064134926101121f243e788411fee50ec0d1405f892e199c2f18edd01a6159c899878b0f920a3ca898eaa8087057c2ac94ff023e010c8ed87ef000245a490540438922199c78a884f014214b414f873b0615008e00b838b002e4c0400b84510046010c1068dbc8087008c00b845100863b743328566808712446d986bf1a91008e00b84970cce114404c8033233e050c20f401780a2010c011801700f6025c04d805f0ab2028c72e84671ac1028e09e855900a209ac2218d1b0b9a02fc72a405f8086008c00b807b012e026c0289099025a017c2ac80a308ba3972051c559092a426409680a301e6110c058922708d612a42de80788163014472a40a38ab2106402881cf034612fc3f7821d1e2a536c72a405f80f6426409680230086005c04b809b00a2017c2ac9027236a1fba04dc0511c9a28940ac84810ab201442468053073e467c051864f083e0fb42ec8a89092a280c29e83e6812f01ec01c8147012e0a6403d8039028e025c0588043017a106401180510132156409284f50186358404d8efa818701443c1851f1aba21943fb85cc817f11943f840bd80f6005c01180511dbe467c20f850502da051c8b2825104f502c6172807b802e008c02182cf00f602fc05888371afa055405e8559046610644f48439055e066a05fc04300f6005c0118051016202f420c80bf0a6e358205fc0430046005c03d80b1017a106402886eb106e02243e78ff70186156437580890f9e3fdc3e88833269a055c05f40c380a215640d1934d01f2057c6ae40bd80a2320c6a740b180860b3c03d8017004601446e58cf51b72156439080f90b9a1064135813d08ae4d8c6e087f1053a12fc94085732485026e07c855302be4c7c8a881a080f7005c011804300a2026c058883700f602f472e855902b21f8c3f8876a817b010c0288023002e026c058883700f635f404487cf1fee1564028876b1a7a15cc9138e5480f7393427e869100f63b7a058c0511b9636146dc85590885026e00b802300860b3c02880b1013612542828033016e02f441b86eb0186337466c8a250ab22ca420c87d10f9e20cc7fb81dd204e3c040ab855f25f214fc1c0817f072a0ed41d987110636033c2588b590d1a073412781d31d720ea417d8aeb00ee0912061c051017a20dc01980890fa21f3c447883310c2030c20c810f02ae1f52087d2f9070203fe39083b48187125402885591dbe489c23582a902da15cc32883d0817b372c6dc85590e4209ac09e80c3017a1462061c13d0832218c43288330fee0ed446e92a0817f1c849c588568137005c011804300a2026c41b86eb08ee)) (q (ReplayFast.packedGroup 6 0x53c43908419017a223410f88310772400a05ec65529e2106491740b9807e0c9c02d8206813b125c2f782b50ce21934224951e8137418c05d40998e2e156ca6c409782760f4a03fc8d705d901ee112800680a7112c39a8aca80a3106407f40478cb629b200bc017260201fa00bc05300a2026c0238097002e3b2c03d91171d5d01ee0298017013201fa00bc05300a2025c04d807f002e19f4653807b1de1026604c82aa8137014c02880c31aad025e00b8f71017101fe08f8053002e0144063809b1b963584023802b00fe146c24682c1026a13f4a6187c90f9a1f3c4208f9310c202f203fc05300a2026c6e580c71ac200ac0238cd919ba336c04b81ed002e01fc77d930516725444421884901e603ec07b8e5d00823fd43e387df287e22f488092f522521b4c25f854b09ee085c105815702c6166c28886f7104215a42f0409b812e014c00b8051013611a406984950ac20a6ca1292f10ca20044060802b01d202741368fab0f923c5402088030ae647042398fb902ae4eac81f409d9936027472340c1812e11a400b80d30ac24bc414d84950136031c02980511aca351407480c081a7025c7b184690136014c0288125008e034c020845b097e4bac06d8fab0f922104982813081b7014c00b80511da2036c267854b0aca2dda098d1171d69036e02980511da23a8464d897d1eb629fa069c0971ec611a4029801700a21a0c9ec84a9090e0104401859100f63ad477f82730e2e036c5148a75053e4a247bf80d30e6a0e7479c4125812e3d8c04d80c700a601446ae8d39282247ba04dc09700a6005c0288bfb17f2010404d8daf08d23d8c04a880308b6368c2b984bf04ce12f46e3854b13ae373c2b292eb246d026e04b805100a6010400b846927b2116c0ae8dcf097e026c6e340c7812e014c00b805129ea11ac10e92eb018e049400b809700a653d410e92eb097e489c367846b00a202640988143028a3b446688ccf0206131403c93ff03fa0a743c64145824a04c4028801700a6025ca7a922708d6087425f92eb0286086401b810300f217040fc8aa7287e152499d84f724c1050e2b98dc71b7236bc081826b13ae01e46e785c10aca2a9a098c01700a6025c092922708d600dc04c8103029e01e486993ff019216f4254847d228a07841e781b8824b005c1848097812e047e7b88016812f02e40298051012e030c77a8d57023e3b2c7d587cf10c209b40238711002e445c8368eaf01e61ac401f8e55117a4d749dc411f8172030c0288053012e355c77a87110056014c00b8051023e3bc47bb8e5529861f343e78f9310c21ac4558411f80a601440238017005633142a584f7063a0e2472a8bc91dbd030e0298051002e047c77885610249025e028805303da030c05c8cc3001e12343418ecb04da025c6ab8fab01b641b43e887c905420a9407d80f70cfe223c42088271df2428c44181f521a9025e04b8125802e014c028846f2a2e29bc2ab8ef8823f014c00b80510a9613dca8890e90fd63952061c05100a607b400b8191013202e46618ef511aa123408f8d5701863b2c1368fab01b641b43e482a1054a03ec07b8f151082209c8d093052146220c0b285dd0b49030e02880530186005a08fc09727a1030e06193e91de1030e029801700a2152c27b95111172395442181451fea0d5c76f409780a6005c02880c30aca128c04b40c794da133c77d40c380a6005c02885610aca02e40618ecb1dea3be432c93f08187014c0288ef1018601ec6ab40c3a7ca005a05cc05300a2370204bc00f2a463be2029c09700a611a478e409780a6005c08f80531dba014c24b809707e6178c1f380170aca02e40a0814f065902e600b8053012e15942f1849707ce045433383310b520fcc91880b91f323e1c399805f019a1a5c0d680fd07260c4205cc01700a6025c2b285e3092e0f9c08a8667066216a478e85b70b5e3d2c09285a707e602e42a484f51a9648c439683d707ba03340d680c3018e026469f8ec72a1247e2092c49707e6199c2f19231059e0a4421681a51f323e1c07e805f0282033204bc0531dba014c33385e30c2e125c1f380170aca025c198411f8cce4fa208ac6cb0965043e1f982870e65034e53b82d90eda1d9c5b040c781a60c8416b40c3a52a0c540914053802e3dc402940c184da038c38b855701121f443e7888f10c242bc86540bd88c64c8ca9a806481631a549fe409d826a1c5c5074053a632014a04dc78714fd01ee02393051086212483f87c70fbe3f847ee912904c20c02029c017013a014c058807b0136355405e87c90bde003c4ed40bd80563b247f094c306c220da04dc66b013a02c403d801700a6158413880c1013602f2060cd3f1ab209b432c85570e2e2c9c41e8b951a920f7c1e58ad1168e038a05ec1f127ba00aca618fab1c8102c600b802300a501ee00b807b00a7027424b866b0162352c0298eef1aa63b1c4158faa80a719ac24b8052816319ac24b807f0162005c335809d092e014c44c8ef3017a02fc2ab8396817f10dc1fd40bd89ea13f47288141016e36dca18405380fe014a058ceef00a7124427b854b099e014c2318217108e176443686870a4d028ea898f5b06ad02862a58d52813b005c6df809d014215846d4866b04e2370c32c8557150502866de84cf091a0264a82849700fe22ec423886d0a9613dc10b85270bb2) (ReplayFast.packedGroup 6 0x194c217818105b23f3c68f8d211a460adc341828b24c90b5617d849905b64a1205ec755030602f20a4ca8914ee128c54a40858292349469382d51a42182c27b848f00fa02146da42e99a4e0b54690860b09ee123c03e871723d10b5617d8a3f1a49052617d855f02920bdc690414985f60b9403e860b029202243e487211a460bec16a939685cb04b43e0809685b711a469242d98bb60bec16c87c129024a5c09683811ffa348a16cc717012e052216ac4fd252e13c2160d12f0a4d0a9624c870682df13dc9cb816e851b1f443e7880f1fee0ba48e5819e845b2b6c5b79171165907a65948f5b2639013e13686550bb601f4015804f1f55074e76581d71a7d035624481d28183104411640bd882202b2033d2b1052501668d382908077016406081d501aa099c033803b005a089405e828d1e4a222c7c987fb03d2002c95f428d8ae62ae4138d2c9055100ee01d82330622016406080d504ce19542ed92c9062e3f3414484bd012a0a5206ad2b1018201642ed82930ab24b2403780d5040f11a429c40c18182081c138828d05250306152820700b20c3406082a8854b4b1c138c30d040f4b241039005217e0c6a060c26b027a0302103c2071ec60c02103c0590caa176c09e826b1f9a030411a829b0135016602c900700b20b0401e8afd040e42fc179420780b20b0401e8afd054a081c0fa94f1111a218473f84bf098a131c3bb902f02da0a3a02cc0591ee24ac417940c384ce030a02cc655200a4b2402c826704e21c8416c84fd026e0b5416042d99ee213c2138c2a9007a11a4401857304e10b562348b3680b30c741868301026e13f423483ba80774abc93c82d908d62ae42b985f1097e426409692ab04c2176c01d806f0e42182444688610a2e146427e84f70a920c9c02c829080770b6401d927908d62ae42b985f1097e426409692ab04c23c9444688611ee20b5415242d9a132054c0a392b105520ca4149848b275900ee2358ab90ae617c425f9099025a4aac13085db025600ec32a8f25111a218487a92f328ce131403c8b590b820b6413d867f0f1d0b662358ab9092a209201dd2b108d64aac13085590a7200ea16ac7210a32433c2a49253051d030e0618ed280cf0b54234830d0106089403342d588de0b4e2348294859b3dc4129406783b64b2403382c19ee20bb2033c2a904ce122c32a8067052a42640a39391065109c62ed8301054a099c57e815d1e4a0cb4457841e80cf00b40268419101a019a0edc27103b50aee9b0885d1cf109c67b182cc83ff178c2c78f1883b70b3423483c305a60b6c0ff81db05a907fe16682d305b644f41608469215a15cc0ff821d25d612fc15d83c305ca13dc267848904e2099c32a8db513ae268433f82d885a707fc15d83c305ca13dc1668469099e09c4026933303ae211c42482d910a61f1c169839522aa13ba169d3d905a50f0e98c82cc85a7432416a41ff859a12540ff82d307de02521e0c26726c90036006939a87730bcc87a8290876b0f9c81885f30b3e16ec33043b39a9a4cd2095c12b2805005e00b8878875f005c2d643ab802e17b21d4c01709b50e9e00b9448874b005c60e439f802e307a1cbc01718290e5600b8d668727005c60b438b802e341a1c3c0171a110e1600b8c1a8707005c70a4369802e380a1b0c0171bd10d3e00b8cfe8687005c6054337802e304a198c01718210cbe00b8e0e865b005c6eb4329802e3762193c0171ba90c8600b8cf8863b005c6e9431b802e37ba18bc0171a010c4600b8ba8861b005c6f9430b802e3012180c0171be10bfe00b8cfc85fb005c60342fb802e33ea17ac0171bd90bce00b8de085db005c6f242e5802e35ca16dc01719c50b6600b8d7485ab005c6b542d3802e2f52168c0171bb50b3600b8d6c8583005c6b842bb802e35ba15ac0171c390ac600b8e04855f005c71242ab802e37aa154c0171c110a9600b8de28543005c70c4299802e385a14ac0171a050a4e00b8dfe8523005c700428f802e379a144c0171a090a0600b8e1284fb005c70d427b802e387a13bc0171c4109c600b8d6884b7005c6fc4257802e37da129c0171bbd094600b8dfa849f005c7114245802e342a11ac0171be908ce00b8ba6841b005c614420b802e308a103c0171805081600b8c0e83ff005c5e941fd802e30920fcc017184107d600b8c0083c30c9483781e0802b0cbc00a40d3a3ba1f3c7fb80d28173163c05c41f18bfe138a0f7c01b002603220f6c01d2261077603e808b0912133c2a584f70f921f3c427930f10c20e8c29385dd0bbe433c807851507fe231c8fe414984da05220edd3e3086504c643488950a5e472c09841d3899e520c45c41cb89462df201bc46f006e489c412807483731004179825e804f092401341ad8a0e14247cf92df0e221ca41da92950702407a0d1c5a32331026e2fa82cf03221cd422585b520fa026a0d0c67f1d290616281870507cd05fe3ab8cba82ef33d49fd8cf682df216c44393fb147a29fa0b2c4fd230651f20b1c5e9050e44fa0afcca704fa4f640b785cb0cf504c62ed813082b3032c06680b527f105260448f112451051607180888287176c13a8f3e8263194c84e4125856236ea08fc38f068503fe1488cd681f704fc3c940e9a9e23f2c28f40dba8e23f2ca7840d38ab23f92063c5db0caa3f3a061c225005a3e4c3fd86c28183)))) (q (q (q (ReplayFast.packedGroup 6 0x51401d8386825f0014328813903223d8c33a867f1a6e350c1c58bc71ac6126490b84210a9204bc67985f1157205fe367803d0cfe19d47b180110ace05b424183b482db0f9c18f931482cb1264241863d030a151a097c12f005e0994146808a82bb537c6a14145a9be0e2a09cc005021b043468c81391a3a06440a28d11084219642ae94e70e2e339455b8f7304c245c409692c91a261cd41168b690946052629c8475166d051651f8320821b04341904139864211a433f8f44821b126447c4005852a00146ab813904b2028609c92c9027200146ab8295177e2ef405080e705961c8c1648435029e03f40638565038502866aa8cef0142354c0868d1509fe056c0a28d3f243a1f2442782ee828b02846a980051aae0a547ef80451aa1043609c810d0142354c0028d57052a20d45a490071fda0e3439d8d3f19de34cc43a84f702ae05ac073854f05d61f2442784cf0a5504e614a80052a3a355a086c0050cd6355a063c4350932053c07e8325019a07bc55a80ab248e0fa2050c0051aae0a540508d590cde4d9a050c295000a355c1cd80a11a9200846aa8d3f018e039ca7382c0818f0a5400293a91aad02860028d570732547414a4021800a355c14a866708a2115401086370a7a20d2010c0051aae178c18f8bbf177a178c1438306800b0a5424c80050732008467780a104aa031c0f88d54818f001414a80a104aa345427e808102ca0b5469f40a1804233bc14a800502ca34fc6a9848f014235542ed865504d653c47e6888701ce4c948068d148143008467780050732028433a83e0814300843e28cee804300140b28d3f052a020c09f82690042355405086510cae356459e80e7018e354c0f4871105b1031e0b28d3f0142195c6ac86510abe0b92050c0211aaa059469f800504d204fc0418399052a12645df8bbd0142039c20c8139100a2ca414f87d1154620cc2f48d330cea031c6a985ff05b605b418f871102aa3e7c92a8ad8818f00846aa80a101ce059469f8005083204fc402829f0cea0a5424c85e907ce09a459487cf10c23fdc3e88833177e2ef4314854f1ab24dac0d68d14814300846aa800502ca34fc14a8b3d1ab202846a986290a9a1cf40bf40a1967a3b62010c00502ca031c69f40059a92188414a8499000a537c05080211aa6043425186791ab21c1c2a6945c821b008414a810d167a1cac16c410d852a126425585491aa6059469f86211ab21c1c32b873d0291008614a84990cea12ac9f4929700410286a9d8294800b059469f82951aaa00140508d53021a33bc03e826d02ba205411880e727361f248858144846309b403e830282bb059469f826d00fa354c2ed82a501ce2ca498787c8821b352400280a11aaa0a5424c84a7054a401c01040a1852a126412a815d0042129a002cd55052a02840028d530ac209540104005894635240028d15021a146c15280e702ca34fc32a8230814335546a481651a7e0a541748d53000a3454050816b01ce0c042878cef04da0c0e3bf8b28860301f4086c50f19dd02866a985db052a1264054804520d602842c98216800b176c14a8499010200140ab80a9008a085a002c10d010213dc24785db02ca34fc9648cef04da038c80687c9011600143f442e99aaa0a5494b8d1505820a540c08bbf177a0ba40738175140e10ac0a781be85d313f40b28d3f00fa54bc90e42c1a59233ba118c13b0f71059614a81650d0a126415b8bbf177a0b040c08f6903060acc118830482cb059414a8c430581059624582950c420b0417483011a2a02046ac8cbf1aaa176c0b280e6860352048c98b3085d30a5424c82c10ac251dc01042c1852a1264798829528da01146a9807d058235542ed8216858300748898294854b176c6a9848f0c420a5424c85490aca0a946ac873d0ca613dc44b8013003a114c26789a7058100861808cef01ce0a5424c82e90abe35641818d3f0042539c2519285001d0c0e2af8d590a920c3c42d8d1509fa020418193971aa90c0e14a84990306060415b85ff0cfa0c0a0c1c183267d0c0e14a8bbf177a0d54a70829505660c0a187cd1509fa4f2c9a18d550e22117a174cd15060233bc07382e91aa50c0668a80e709fa152496480392562352469f80e91e6a3552010cd1501ce04bc1678549052a126427e82e91aa6157c6ac86570842539c6aa85e907ce14c417d8021277e42143f8871120fe1cc43fa8d3285f72d9c567844b07aa0f649a0402181e6152426f904324c2112c130934107b2045401042e9825e1524247815b0fc61fc4434852922d24de420642d99aa633bc073848f05b10b962568469297e0a5216dc31f13210b662ac829509322efc5de84cf22d6345416c85d907ce1a9430b42d989ee01f441182170f9200048ed40e785b6021417d9217093212a433f8566810b039c69582d9010a339a16cd2c905f622fc690849907de0954278808101ce34ac69184e31a5213f416ac64129e1095624c811782fa52040b682550159039e2f782fb058e0b5469388851a5a12647e180ad002600740ab817d04be416c278830f07360e041308d291a42039c1b58ce681cf13f417d818117622ebc17281170fce1f9444788330f9e435435587f50ae6348c0738d1e85ab0bec24c851b08360a2e1638fc3015a007402d8aa924360622042c2fb09322ec45d782d51a52176c0428d2d05d2) (ReplayFast.packedGroup 6 0x4b41d5815309fa0cbc39084192109008e01182b1000a00ac03e820b03f2019413b926d0556008415a84f70a9603ec197843723a247e42ec815704f204940e8927480cb0a6401190e10561008e0328023000a02bc3df907f010902be01082ab00563ca2042c02123ba0aaa032c27726020a62011c2b50ee200160118004808302dc05480ad25d2004c02d831508124dd4057403d858e3f0c14580ad003a016c0e29354800b2bfc00240038e42176c90486070006221a014c2c7093202b40b5866b0ffd008e0148117097e019401e8023000a01046798ba5174633c467a808501ce153c06d8ced025e216c9b080e2825f01040118005022e33d425f803d19e600a404280e700ca33c42a780db19da2e8c5d2800d22be038e0978ce48007000c9cd40858046045c0208cf500ca33c427b8029007a33cc32a85db000a12fc2a588290046076c24c8cf500ca33c401e8cf3010a339404093950262134467b4041800a010409d80e3027e039c042831104660c5c097c39101290216357821b071a2eea020c041005204bc042865504da176c0738065097e1dd47e7841f0d2213d40e29336810b00a40738005097e00f4042883704ca15fc69b412f800a00a425f8065007a04bc6ad90cf10ca1f4c3fa8f631a6d04be014826d0082001425f812f01161f3c43090cf04da19542ed8fc70e2e01941448d5f09321342097c04100fa0014032802f025e3d8c69a412f8bb612fc24791cc8083045c01484bf00ca00f46b08d5d04da1dd40738041219e216c43288410fa61ed2020c387179a008c67a821b01c500a608b84bf00ca00a401e8d411a8635142ed848f02720014014834f093204440118ceb176e04bc096813b027e039c05b804100de08a40b58e4f00b60824057413980ca00a46a0848f007a350c2ed802319d6038c097c023005233ac03e8065042904ae1a08351048e175208bd31900090216032803d0eea356a032c021010a15640958065004600a467581db022e068467b809b0842196438b814902721f044f5812f0cd633d209cc023005204ac67581170cb20084042842103b604e4532907d0cd60f3467a9481025d04e608b8717004600a40958ceb0cb2076c1df83d929022a4c672866b027105264f48a6107b22a1a09cc023025633d40148ceb022e0084042875d28fa218c4478177280615cc133925d19d104be011812b004202142af8cf7022e3394040947d09fa54f2095c029022e04ac136821904e634bc2bf8004825704ac24a8129022e00840428029025e0d3ca738244825f045c0108085005204bc59487d1111e04e464d8d651e4a15cc65780048273045c01080850052500ca738d44825f00640978005022e0084042802929ce2edc0888094825f00645e88bcf012a001208bc03d071600840428495005204ac2548117025d04ae2348004805300f4014814b071500a60a580288143072c5c8402985a6001401181db0142039c09d802905123d8c17f8273005e022c3e7886122aa4cd2050c02303b601f40148289007a0284234931127b20e1c0b78244805300a414d8004805305240a58387048a194c2ed802303b6008404287170ab600a413a8273062e0bfc3018021010a008c0ed888d10c24d0c12e813880531c5c01181db0276194c2ed803d02563f1c25f802915f608b20a5ca3f0009052604e8004828b179c07440658046076c01080650109021e09d80870a2904361f98f5881d312641f34065804604b409987c119c900f6980800480470194011814902b9008e01188bf007a3dc4073403d80ca04346a081451a8a176c0028023156e098401e80910a9e05d4688814b040e03a20bac14500ca04346a08d45091e176c011900d10b649ec0ba410d828a01946a28023000a00840428255021a020427e953d004202140328023000a156412a810d0c9605d696480e8829322fc0114145a702008a074c8bf00dd0196a6f8f7100ca039c96487c50272156427e8145200a34dc69880e91a71051601c809300ca40141b582fe813f133c4e94065800a01947b880e7059e1f142348145025e3d12032d2c9000a019401182671ee2039c7b9812d2a3a027c2349216813f353c23485f1157212fc2b9812b1e4a46341f640658046537c050809f04ce3dc403280e6813f19441f140658ab211a4390813d0291008e00293190359008601195330ac21254032809f00410196a998175072e019401194df03b6013488b8485061901960ba953308c20a4a011d53308c205d41498f77004605d4a998328804754cc2b08175010213f47b881db0462008c7d5802b0f921f343e78f9310c254c4150867f009a4e5c48b806505320aa4358874b08761ea2011c1751ee2076c118826d026a54cc14a81751ee2076ca99822b0046545c137865105320a8418685db0e2e00bc7e3423182ea54cc1c1422d805602820baced90ac605d400894be82eb05d42b1849d03024a0c116874d0822135c2a0422d8ac605d49d58599093a10c20f8c6c10e5d029e13d8cd519a6029ca8c8d5e814f3bcc0538f631d6d029e13d80a71b923bcc0269117147e326a053c0a71dfa3dc495892c91d22026c64d40a784f6029c9398d5e814f029ca6f8dc8814f029c9368e90814f09ec33a81f1014e326a0f8cf711b9209ec1168d5f009a3354669911703e108b613d92db1de507c605c8eb6835b)) (q (ReplayFast.packedGroup 6 0x12e4344870f0a12183c11a94890639012e01d804b011a0c32025c0630045005e02980232632012c02980230ce20014015801700a2064402484f70a9603ec05f82a880a7012c9f2801680a3012c00b8383061200be06c8382802f005c02581bd000a49b402580230ce2125c0028017009a547c2a48ff3013a383439d828f09ea035200bc04b070600bc0ea8051002e008a028c331046e012a017c2ed01b60c34017813b04e6022c3e8888f0f9201f40288d4b05324e6ca0180d30501012e025805301c603d4051800500921dc414940a3806603bc176810300920e5c1988337040a0a4c18684f70a96028c154814f022604d419480b71c9e03dc8a782112181044e017807d0fea1dfc0ee40f7829e040c01980b717ce50fc727914f02d243f486040f58096014c17680f50096014c071804902c20aa207ac021007e014c07180ef029e4974195929b26da09fc3b985c1065204d45628ac709ca13742708a9d0d6e040c11640ef84da0a4a071c38300a7012c0298361004209f4071800508d608749138103098a01e497584cf01de03d40fb8b1e81eb014c071800508d6087426280ef00960d8491384bf004209f42a5839f074a095c01784c30d6e28942be82d081df0da4134811f01e9038e025805306c20da40778fe101c620da077c02125fa09f2071c57f01e9014e02980d9a632008a029c04b043a489c25f84c70ae6036438b855701c60bcc30590d5111a2184029851881c70874913846b00fa0084081807925d6038c148816f1a960ac2071c5c10cb216f43c740d9a44e15cc025807d01b2326c17a826d0042029c27b84891b6a352c15740d98096545c17981192a2e0a3c2a5828f09ee182c10e84c7097e4984029c3a7029a025a028c46f01b5012e028813b0322012c088836906860a4c18d80e323de1f3c43080db043a489c25f84c50d2203bc1dc404b81b6014409d807d00960e0c18680af29ce00bc3fa87c908de034c140939b040a0cdc09d81dc809701440c8821d244e12fc2638117009603d45128691029a0362025c573098a12fc2ac813b04da2ca434887d109ea223c7068053009607e4105811280a3156407b80db1ec6014208fc3a5073e047c51241178ae6131425f8559027609a469e87750d220e941cf827d01df13d4089405182760644041838304da2ca43e887cf111e20cc7fb886101de0aa493d80512542192c140838102ae215c19440ef86620e5c92e80ef0ae6014c14c40f782760da414980f7000a008c2bf802b092e106c03784f501f503de1a1811108d6087491384c50ae6047c09340f586d2099412b40e384da09cc18d4065825a04ec03240d989fa0b42069c49502520a82032d09903b5018e73e825a80a709b4792404b811249843e884f7111e09f415a8f250521012617680210501008e011805303b6019408b8049009610bc0bb40498092012e08b80630042012c002805324da076a031c2351ec60a02025c0e302710126011806500a6076c21780f7022e0194002805303b600ac011812f23b61f4444780630096050c2ba8063025e00ac8ed87cf10c21f347c9813b0ab2034c82090550a6e03eca3883f10442089c02484fb119d018e1c981fd05360812025c00500a6076c08b80f7025e0194011853703b6176c139802b025e476c3e8888f00c61ff40258335066608840e384251f0a0792025c1db025e04ec02583f101a5018e38e85770c11012e01591db0f9e3fdc3e68f930fa21ff409d827301ea012c0318227084a20ec41c881f0ab2067406c814b0e2a13ec935414b80fa476c3e4936f027609cc0a584c124c5052e139807d09f21ebc0e481d910ee1c74a6c412f823209ec1478281052211a49ec411980420bd414d82ec8097002c025822706b20792025c04b084903d61b180f5089d03de08b802300ca176c02981db000a00ac7d5826d0caa3f3c7e887d10f9a1c5c447880f0ffa3e4c302814b02be2d4c08c822505ce0a9c0bb812f03ca002c03180f91f561f444078655023208943e68f930056018c1b1826d05ce0a9c2ed87fd16a6052c7e887171f9e109c41d80f7103d04be015835902ea04bc3db4177870a083414d833682eb0d64213883b102e419a0afc0650046195402981db04da176c002802b1fa21c5c08b817503b600147d587d104da19542ed888f0c0a15cc7e7815e82eb08d4128829b0619057e92e8f630551057609d80d282970a8c11182e6827308d40108252825f03d496b4117804613dc03285db00a6076c08b8004824b12fc57f411780fa1e5a073c4f703ad02be1498265061901960329301015e0014011805303b6019433a84f7009a083c18694e303ae0bb488b82a102be0a4a057c065015e4c0414040af80ca014c0ed80af0009038e7b182ec81b749b400240af80424c0493682ec80cb01941b4805300460014057827d09ee076c1c1846929c6075c1b093d9049d02be002805303b600ac010916306c10196002805303b6019488d8256810b1f347c990fe80cb3d8c1c1405380a63dcc011803b29be0e0a029cf7129be008c01d800502a628941b092b100720da41c180f90b9a1fc43f987f91f263d8c40182570ae600b411282631dcd008e01181db29be00149588f710556156407c806525920aac07c82b104ee0cbc3908419027a1df4029829905360ad2032cf7105564ac415894df04ee) (ReplayFast.packedGroup 6 0x252029d31901ce005c0218e77005632bc2b9849908d23d8c2c684a91cc239d4328867f04e6176c64d8605110e2244444804d091621043e9813108c6022c73984cb00a6080a073c017008632bc24c802101f604042c684d11d9e039c64d4101808632bc2c68ed481f7005c0218021022232bc2b9849901f6326476884691ec613442548ea1193619441398741148201bc09a8aff0afa391a07fc14f058903ee00b8043195e15cc24c84d11936005c021802100fa4fec443888d10c254c49cd8c8f0436390a07ad06f002d03be26780a681cb010c22584e903350126021804881c7005c02e82131e19030600b86d5018202b206dc353069a0622043d381002d01fe82d80168097010c738860b1b1d010e00b8855002e0b3c02181a509320adc07a80e30042036c043804b01ca43da025c01700fe01f4025916f000a32d466288df1869039600b80430d0610f407240bf8e7a02843a74043810e005c24c90b501f6010c06d8e888087005c07d807f0086315c1678b330d0a126415b80830c4202fc0c091671ed203ba07dc01722de0014936807e8087005c03f80e3009645bc0028097008649b47454043802e01fc8b7800500fa012c07d91dd09e2010c27e839b10b64e5c74440fb802e45bc002807f00561f243e687cf10823e4c4308043279646642389322808701fc025804281c7005c07180fb004228fc77740fb802e45bc002807f005603ec3e68f931e5203fa07dc01701f645bc002807f0056065c07fc0ff002d038e06d801701c628fc77a40e3802e01fc8b7800529c6038c07fca3f1d0d038e00b916f000a03ec27f81d701c628fc77b40fb802e012c51f8e5281ef13dc2808dc081c7005c2b282f680ff005c51f807f01ea1a0c07140f5802e126445a40e380fe038c21e80ef802e039615982410609038e00b807f059e069424c82b721ee0d4c45f80e281b70e6c00b407f802e1a0c24c84ab002e4ac434180db056601fa071c01717d6126415b8bed06a901fe00b8a3f17d612640c18181056e02b403f80e317da459a071c0171e1a126415b804b068209041ce830502aa4eec0f740db802e036c9588a3f1b79036e00b80e309fe020428d916f000a1e5c2ec80da81c7005c958804b147e35fa06dc0170932012c1598f31015a007402d935904bd034e01583b2813f00ac04591dd06c9021e51f80168097005c51f804a80ff005c8b782f10a8a0c12033c54b09ee019a025d2b1002e027c06986850932028c8b7804b03221514085843f1f7d012e04380d30d0a012c03f80bf01b3159404e409f802e021c069804b00fe45bc00280d9256202fc04f926d1b79027e00b807f0096034c04380d9256202fc8b7800501f21264076809e817f3a24742801722de001402680bf1b1e176c03e821681b3005c0b5861c810f005c0698685009612640518087056e0af4056836702ae03647b4862281b3005c8b78005059e2ccc659855328dd035638d87171449034e34180d281431cf426780a081a7005c0258499095622942b340bf9d0e3bbca718dbe815f3d1400b40a3802e016c0bc80a8813b52fc00b408d802e14240a24087802e126415c817b015901fe42a801680f304fc033406b8b864792033c02b11d1019626c8a7880c727644e782e31395016600b8e0d2a3e19ac299883480af3d2400b4053802e1414074817d093a470c2a381650abe464c81240518f965372025c017093a51da024cb7f00fd00ee6a5800480471e9c00bc0231a96008c23780170cea4c04a6f81db072e0cc402580510502012424a94250a9217a410784bd07ce02bc16d84f50075014600b93010096008c23794df03b60144072951702060c34150807927fe1d0440082a880a3005c98082ed0aa6012ca6f81db0046133c14983af091619d403e84f70276014418680af0fea07a43e887c90e2217a4407884f261e10a430d8527050e18bc38082a880a30ab400b404b802e4c041988397004611bc0198f2d2222090c02b915906760eda011c023000a005ca6f81db00964c0433a81ff061a013402894e311720bb4421884920fe1f1ca8990910552087c07f4051802e012c980839702020a02025c017000a0134a6f81db0cea4c041499117041e0c3201dc711010d00be136818a802f005c0ed8f71256200ec1d2839f06d20d841c1809508d21a840178d4b24f2519c51287c525e6007402b8b5908320b442f984bd00f21ab413e81870372056c2678ae2805f00bc01dc01703b63dc402882ed00a2005c0ed806700a2012c00b81db00a600ec14c40539a960014340827080a3012c00b81db00763dc4958805100460ac40fc82ab041649e484c806500d6099c2ac832f075612f423282b510d20bba028caff098e131401c880308d207547b892b1092e352c335951f000a04ac02882f303ea089404a902902da1a2c14792eb0c8e133c2d88b0680a34ac433581d508d2352c0958005092e2bfc26384c50072200c0288111205205b402c40519a96001407c951f0a924ac433581d508d204ac24b80391006160c2b98aff098e131425f8f7104ce08949b2805100a6524c04a902902da1a2c2bd86470b622b0496483a880a715240a9814707da0aec1964051827a073a025c01703b600ec01c8f7100963d8c57f846910060b3417e825b0616131426390350b06156424b8d4b012a40a408680050d16))) (q (q (ReplayFast.packedGroup 6 0xea02bc0690375000600380008077030405f40018116000402b8085020200ec085848b00de14d407485d9201901be000808b00ae0214080808109fa00ec0859397023e002c990403b8116008408b8087023249b401d4057824e00140458021022e0004936811900ae040404084fd29be021c037408b8002213c420810d0a964c141d1800502ae049a037c11f272e042a000c85b0016044c088810502320004092810d0a96022c08b8175034a059c080862923b201bc25f8147000a056c009815882b70444089885b020a0464092810d0116045c000817502ce18a4037854b034a04048ec84bf028e053c27b815b00364dd40c3819682b70444089885b020a0464092810d0116045c000817502ce18a4037854b034a04048ec84bf028e001400581598132055ca374147829e002c02a92b7020600cc0af80e302b1022e082811900021f2404541258002041408c87c90042045c045d1dd00fb051c0024001820a04643e48113022200040868021022e4774021c0430009000608f8105023201f442d87c9024a045c8ee813b000a4c74093815706b6133c2448001235217e40454125823e13dc2a5835700de044c08881a5029e0404a9881670876159407e410590b6537c08f8105259201ba082c105021a49ec7b88116820b008402b8117259204042ac864b00dd03f69ed81bf0386014c08280fd01ea017404a40b38bd203a2021c46f02b501062ac91dd01661f340ab8f9303ce026201ec125007900be98b8faa80334c140534007803200bc002926d000d008e0218022802f010400b41a58436005a063c0c7002d00f601e8016817b02f400b40e981d2005a0d1c04305f506760f680168053005c0218028832f010c0e940ed81da005a05cc0b9002d0636a7980168317078400b4189969a005a012c0430049061e391801683071abc00b41818d7a005a0bfc0430b6901de021807682fb010c0db417b808630aa06bc04301ad05e60218b3a82ef010c5b94175967a005a0b9c04316a105c60218b0282df207400b416da10e005a088c043022105ae114801682d3166400b406f808601ba0b3c04319350596a8a801682c3547400b40e181c2005a0afd4c7002d056e9e4801682ab3f4c00b41539f86005a0a6d0f7002d052e99e8016828f49cc00b4145a64a005a0a1d217002d04fe0b38016827b010c8b84139808640ca098c2c9002d04be021905082571f0400b41299f82005a093cfe9002d02ae055801680bb017400b405b80b6005a092c49f002d047e0218ec88233010c6d44117808639c2089c043191504360218ec68217010c76541018086390207dc2bf002d0296052801681df0b1c00b40e78086112a06fc0430899034e02184468187010c14e40ad8586005a054c043048d015602a8016814302b400b40998152005a04acf0d002d02160be801680d305ac00b405982e2005a029c173002d011e24e80168017126400b4007802e001c02c8053008e32bc2c68591005e00142b9849900162bfc26280691b9a2ffc5fe816d018640a46e74069802e010c017800b15fe131465785910932163400c800500a6016411280471ec611a42b9806902560f045f9902f02d901a6234882d195d002e00b8caf0b2212642c6800701be00642ac8053005e001402c8225005a011c23481910ace23c481b951f0b7216f438386d6800f0064017800500b2014c0238caf0b1a15cc3ae829b15fe12fc2ac80f9044a00b482092c30f7e1ef43e187f30ff2210442985cd09e62be400381eb04ce002c45c8dc480b3011c7b180190ab201646d2829b008e3d8c6cf8019005e001407c8aff097e22b202cc0171ec6011c657858d1b42164423484990eba1c5c06f8a7480a7010c0298c9b0536011c7b18019005e00149368d99234e36aa029c043008e32bc2c68019005e0014029926d1b59014e029875d008e32bc7b18019032215cc034951f0ace3d8c65785730032011c029805900d3010c7508daf04e604ec04c40538eba32bc00c802f000a15cc2ad80530056476c3e8888f27f6049400b8043195e163400c802f000a00ac8ed87cf10c204ec069851923b23b3c46d92971c89014e02180170032011c657858d0ae636b49fd888d10c251f46bd8aff097e068c53f812d0f8236aa023c017008600640c88ab71ee611a47a2867f22e200bc00282850b6a4bcc07c89ce8033011c7b89319002e4c0424c8047004211a490b8565018232bc7a285b9005e001400c8f630b2216f406f80ed00a6010c3288069044a36ac64d80bf1b5d01a66d18d9f01423692029cb09161a2c2c583875f01dd011e00b8469242e152424c84a90cfe1944657858d1ec615cc0238ab70be2159c02b828509e205fc62f8c47031a313a023c017008611a46578499095216e47b1802f0b7a4c6400280191b12362c6ca802d044a01345848047110e222c4208f93266613940344047808600bc00280191ec636246c58caf0b1a364c13393192626365201bc79d01bd00be00b849900aa00da00cc017195e126400c802108d216442c684d1242e3d142dc80c101be1524076804714da29cc36884dd115a029a00cc053003232bc2c68f63223639a200cc053195e15cc7d5802f0f9a3e4c7b1801921fe39aa00cc043002e11a47b180531f561f2442080610cd604ac0428c45260a0064733408580a602147d540198032) (ReplayFast.packedGroup 6 0x12cc1e68fc480df0e3c01c813d0e5e0534364832280b31d7400a804900ae017400580390022001c02c813d018e053202cc00b013201643ae80150092015c1c7805d0072008400880b31f46142c1e6869d097640aa02bc02104c2001c005817707e63e1c7c1920302d604e2024c02104c2051404781510271011e005806e8067011c04a402586f2037a00ac03300fe1d74005816f02e2005400080071ee2017c02b85f50cb24a2404b8025077a060c02486df0dc22fb461a81350a49012621a800b02de004402e814c804b3dc40b880d3004a0be41bb81a5026e012204bcf71001605bc20a80010042001c09683d5034e0be405080d100520a7c09280f71b79015e3ae800b02de05c402f8021000e015c0d381410362026400d8013019e027455a908b0166003a02bc75d001605bc0b8805f0022015c0d5837701c202640b6812f00360d541eb83bd0246147202bc021000e002c0668057156a422c04e800f0c1a0f9a02fc16f036a06bc0be81ef013100de0238a68806700cc00a802100161d7406082df002a00843ae800b018200cc0008037015e172c02f80958b5628841718a6880bf1d7401b802100160304023c5ab0ef21d8453540378eba008400580c10b8a29d453b876514b900ce00a807f0022001c005875d00661b7c3608f39021e0cec19e80c70e6900ce3ae800b002a008403f803303523e441e58127006e02a430980b1049a017a01bc0150eba01fc01981a91f220f2c0938007050a184c00780b10ca2002c01087110002017c2ec8607110e224442087d31f564c146de40338eba002c01080c90d99005603f800b0eba005401b8285012a011c0198f9107e61ccc36086cc806702543ae804700660a1400082df012e02bc2d585cb017a0b8c3bc8a20812f128c53a867501a900ce142875d00650256142800b0eba159c0608033819600ca01bc01500fe1d7401b80950ace155c04b8a6081973e4404e4097800e05ea04ac18d000e05ec0cd4037802a01fc095943901d200dc04a80cb012e000421081de812f001c07d835f09e247ec04b8a0e819700040038659017a108474340bd8eba29a43b0804714d50256143807e806f001c3ae83df07ba00dc7d980cd156a045405981f0806f1d7409580bd07be03a400586f30d9a184c01b80cb012902f61e586fd017903a60058055013203c429a80e9015104f634786990e5d04ae095875d0ace001c00586f300661b047d9911f1e720f7c1e5833f019a07bc0c084b5099104ae005875d018103268b086c5014100ce0198a6b14d21d8c530403380662a6c3bd8a8880671d943b78a86802b01fc005875d027a05bc07380df011605c41eb837906ee050c00a80c90eba159c003803300021b6c54282250aba3992064c00b01022e3a00ac75d00fe04f4005808b01ce0f5c06f837906ee050c4f8812b02de05c400392c903de033401980010db608940a58b4101921b3c00a814682971d7403f813d0256002c04580e707ae037c1bc8377028627c4964803300021b6c112816f02e207bc01f8147828e2a1404b855b1b11051e00580958132025429a87888287002c06f837701ce0ef40b78171027a050c00380cd156a02f609980bc8287002c06f837706f205cc003856714b21a8455a86e8826f18ac6bf81371b6504e600587351f3217a402f407f827201fc519413980161d74037c0c1008f002c03780470ea2027423f863f0a7a028203fc07f0aae28aa03fc07f145a128c514407f8ec21d9c3b68a31145e4b04513401d80fe00740a9412780d2198c0934133833a054a093c14b00d211ec04c412580561552085c001021636fc1328eac804719bc0114111800e003c04e40cb8036004c02d937515ae032a074c24d01d103c6081814280e300d407840438022010a019c03300e103ee0038d8e81bf05bc06f408b82de022a068c03301ca01c2036c00b01d9014e02a86a301310016081803301ca001201cc0ad00a60282008c01100aa00cc1fe4011800e01b4a68801106720d1c1898319007200fc0678ad70366027201cc00729a20ce41a383130632002c0688ad7019e004c01c809902ae2fac0ae8c5281a301b47b8814f00420ce41a280610222001c5f58cb318e2327c2a58741044a28642b28cc680db001ca68831301a23dc4a5a80cd007e00cc079806c81a3001ca688339068e0c4c18c80cd01a22b5c019405d80ba03ec04a406d82222fac0368c70822f05bc220814c821300d40848116823f19fc06c4107820e045e08b807082330dfc56b41139d0e195474440c386de07cc030407780ee02aa024c113007e012406189e0822703340648b410d9e005409c804913c102ae1bb8ad680eb00d4089810300e902a60058055015501ce247854d2865018603080a8800b01cc002407580ea0012038c071000904260848004820f041c002411784760012089c23f0009040e237800481cb040c002403180620012019c033000900d601a800480ab015400240b783220392042c313031500de3658036800709d40014081816e0212037c0810e0d011e023806e821b152ca3740bd808e02f2085c7a10001037606e8000820b011c774410180164a12039c05500e501d602a807480e3015403840bf800e331205acd7f0266363a045c37501bd021600d80b5030102060c280bc80df14cc29d8423014100ee005875d0ca6)) (q (ReplayFast.packedGroup 6 0x7c3cc803e8083004c00181910032000420c867f0016038456b811906e2007c57c80288057000c002800108320894015926d0067001c6d9402b800e40147514005803219fc0158163000900a601480008057004c001803300560e6400c80e300c21bbc192837b00822be44e64041806600ac071806106f6063c001403580262a4457c8a4e800b001c0158033003219fc01a80030002105400280130066000402082e3003219fc20a800305ae00ec01c824d04920e64005819101c2021408c8045149d010600980190cfe1054001803300020b5c01d8039049a092c124839900160644509804100c6038404281191422011657c801e808300ec01c80030002105c20a81950e320f6c1ef8a11007f0d74510403b80020b741708a1c807328340004035802a2362019c02b0032001c33f804300fa040c371940c80574db492e80190cfe170c057402994220b8c527401f8002287c1718a908033004c001800702fe4b246e1801302ce000c00380191d620994005801b01f20894020401b800e010c0098cc88033000c0bf8013259200440038009199249b401a40098026001c6e1400581f2018a001c01b006600140018013000e332401080a70016069472b8135001221044278053001b004c010801880131f2442d90cf097e3fbc005805501ca034404c80cd01c60592001c013000e006c0028cc9006600440058415025a053c0d281790176000c3e4951329ba3ac402a80d10212026407181288007004c00380bb0042029c041800100123bdc0148ef90caa000a004c013000e332400580bb0072004402e814d067e008409c884f000217d405980091d62003401582250762007c87e86dc8057004c01080a70016014a006c68920b900267d1828307e9001600d800500361054004800c8047152c777400d8aca004433f93e101f9002620a801b0016001c01981750aca00fc0ab803b00020084096814f1fde20dc3e887c9111e3c4c02280091ca6289485983a100cd002600d800702ea10542b2803b006604b40a780011fde1f4444780830012392ca7880291ca9002600d8021000e05d420a85650076002c019803f02ae04b40a78001106e3fbc3e8888f0f923c4c02287cf10c21f347c9802b1f4a00240068023122e3b7a011c01b006605d40a784150aca00ec0418022808b00047778e51083e42cca78838102663bc201fc03b0056000404180ff0382026441b813701e60114028403b80d203aa019c01b1ee2004c00d80071b8615940ba81110066004c5f681a51afe00846de8dc30a964c14086884302ae3fd407f864b1b6500ce00980070036370c2b280211b7a13dc5f6800b082a015405480e501a2014c04c80ed0386084c0b2854b099e21a4096814f16aa3fd41e28db28037006c01992c901f500ce000860b004a001c7f087cd1f2600cc87f8e648067000430580251fc21f347c9801b271e424200dc001002605840198549000e006c7458e890abe3a1427b803b007e3a1c39094f1111a21843e2889f0a2900fea6f803b8026001c0198e8b0abe3a1427b8549004a006c07d804b071201e404f8e870e220eb43e886790ffa4b7c398857300f63992019c033006f004c0038e8a806719fc04e4025800e315c021401d80aa002c04c80a90062024c048824d02360f9a00dc0071cf500561a0835100c1004e00a801300360984003801d021617a47a6401d800e0004a6f92c901ba098c756401b804a006c00a82610022002c02e8039003a1b7c01d814d06fa080200ec75d008e004c00e82de804b006c00a82610026002c3ae8025008e0b7c06f808b0e0500963ae800b004a000400980150eba011c019803705c216aa019c01b002a09843ae85c72841006e009875d008e007400d81fb00021bc4019403b8dbe0dcc0a6401b802a098401d9013003a1d74023911f003500ee00e875d008e004c2e082de803b017400a82611eca0044003800b0eba05bc01f801d01160dd4010814d01a600045f686990d3a0554136850b016632f200ec00b02de1d7400a826100ba0074008800720260db406b80df1f4600840a68cb5017e1b9401d8cbc8037004c16f401782de4eea009c049002a098400d8013002e3d9407d40178eba004400a826100ba006c0e68057002e000202bc34b069a0cec056813f25f61cd200bc421002a098400d8f6500261d7402b805901ce1cd47d180b3002e04744f140598016028c02e801504c2006c008875d251e0e3c09e872f047a0d5202bc01504c200743ae8f7900363d9405b801b071e004c005875d26da49740458f9b0b821b3200bc12d00163e8c059808d251e04848718be9002d012600a80490002004c1a4860a806b002c02a8099006a02a4038810701e9012603a801b802a098495480130e220054003800b0eba0004025810b02ee1084059801b0aba14dc09d814900aa159c29a8098803717a405987270e5a0054130801d002600440038bed0036285c05a401b8002001c6e08657002600540258bed022a1084130875d00223cec2668675020216fc25b80650345004e388801504c2001c3ae80210092015c009810b003a062405984f5003637046de81d700f9006e0008015000e09947558eaf1c72155c09a851510b6213c267807280271d7400a804900ae05543ae80150092015c00880070016017402c801b002601bc39680b31f46) (q (ReplayFast.packedGroup 5 0x4ec0124003800a00540078009000e000c012400f801a002c0b5400d8026003c004810327a608e406d804280070004008855900060222002c0830003002400081030472004a000c009000a00045f88042800b0034004800f001600c404982491ee2007423c803e80030054008800d0026001400084f700da133c34f886901de00649ca86550cfe268200ac00900f9000e7c580028027002400d401182ae003e0058020801b0024054400b80aa00260078001001600340048fab0f9a3e4c87f80128013002c00480110016000400792c90135004600580091ee200da006c001001e00447d587c91082002c00a800d006d00569368011a00a0024005c01102620054043889300da008c07d8017003e1594005854b099e00ba011c011002a224c00780011f561f244208899260a00b200ac011112649b407c8191001e021c000801f0efa00f401940118cfe000400781a10022401408f809d00da152400a80f90046195401391a70051008e01c84d3007602aa00ac001001e17d40168041005613dc26785db13421e5a008c0110002003c00f801909ee133c32a85db0f2e01b44d04011a4da00040078fab0f9221049828029005a195402785651505003e007801529be002400880f90322041400f806d234e133c011803513a60a5c03b4011a9be03ec0ba8008800f001c085400b8016004408b4041800e044a01fc00b030100ee00580e08007000c0cf40398006299201ac00314bd00be0018b64805b001c742402b800e3a22014c0071de1009e0038eae8047001c6ce4013800e004c75840218016026200fc0071b7900660038dc0802f001c5f640158026001c001800b001e005401081751992029c076854b021a133c0ab8a7b14be017c04c816900b6005a00ad26d0022001c000804d001e445c62b80b91cc9003e009800700163bdc0078e8700421594777802301da4ae2007c0030a6e001c0098005200a003c77b8ead01b23a540168e87218a3bba002c0071b7d000e20a8019000a000c33f804300fa078a001c0050032000c00084190cfe007c10f8015004e2894954802f0065009e080806b0165005600f80e30186000c0c88019000a19fc0088007004e537c1078101016617a400a80610b8616dc30b857106f61ca408a9295167d009e00180050002106400f80e30186006433f8007144a009c05780870b9600d432a8ede804f098410f8033262e3f8200fc02b0006064400c80010cfe00ec01c841505ae002c0208063033206540c98a190e320fdc2af80a50102007c01480c5004d007e00980030032000420c867f0056105416b803b00720104031824b1426066450c841715f2) (ReplayFast.packedGroup 0 0x5800d045e000c00780090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31243 : (runProg 6 (evenMask 217) (s31243,get4 s31243 0) p31243).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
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
  have Z4557 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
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
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6151 := (m.poolC false [6, 46] [58] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h34 h35 h36 h38 h44 h46 h72 h74 h85 h99 h102 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u110 := (R u46 Z2329 46)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u35 (R u1 Z1672 1) 35) 37)
  have good : Claims4 f s31243 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3509,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z931,(R (R Z4776 u8 8) u72 72),Z931,Z931⟩,⟨(R u91 Z1580 91),Z6110,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2771,Z7113,Z2771,Z2771⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3787,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1127 85),(R (R Z4884 u8 8) u72 72),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1899 101),Z6450,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u116 Z2903 116),Z7442,(R u116 Z2903 116),(R u116 Z2903 116)⟩⟩,⟨⟨Z596,Z4088,Z596,Z596⟩,⟨(R Z1250 u72 72),Z5370,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z2313 101),Z6737,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3137 121),Z7852,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z768,(R Z4564 u36 36),Z768,Z768⟩,⟨Z1447,(R Z5772 u36 36),Z1447,Z1447⟩,⟨(R u116 Z2568 116),Z6927,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z992,(R (R Z4797 u8 8) u72 72),Z992,Z992⟩,⟨Z1626,Z6162,Z1626,Z1626⟩,⟨Z2806,Z7170,Z2806,Z2806⟩⟩,⟨⟨(R Z324 u8 8),Z3829,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1154,Z4959,Z1154,Z1154⟩,⟨(R u104 Z2045 104),(R Z6496 u34 34),(R u104 Z2045 104),(R u104 Z2045 104)⟩,⟨(R u121 Z2940 121),Z7510,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z660,Z4272,Z660,Z660⟩,⟨(R Z1331 u10 10),Z5474,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2392,Z6781,Z2392,Z2392⟩,(R u46 Z3178 46)⟩,⟨⟨(R Z802 u8 8),Z4633,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1504,Z5946,Z1504,Z1504⟩,⟨Z2594,Z6956,Z2594,Z2594⟩,Z3309⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3642,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u116 Z1033 116),(R (R Z4820 u8 8) u72 72),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1651,Z6286,Z1651,Z1651⟩,⟨Z2847,(R Z7333 u34 34),Z2847,Z2847⟩⟩,⟨⟨(R u74 Z497 74),Z3879,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1187 85),(R Z5078 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u46 (R u44 Z2118 44) 46),(R Z6562 u34 34),(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 Z2973 121),Z7640,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4380,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1382 91),Z5540,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2431,Z6824,Z2431,Z2431⟩,Z3234⟩,⟨⟨(R Z828 u72 72),Z4716,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1530,Z6010,Z1530,Z1530⟩,⟨(R u116 Z2688 116),(R Z6999 u34 34),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3353⟩⟩,⟨⟨⟨Z141,Z3746,Z141,Z141⟩,⟨Z1095,(R (R Z4852 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R u35 (R Z1786 u33 33) 35) u36 36),Z6341,(R (R u35 (R Z1786 u33 33) 35) u36 36),(R (R u35 (R Z1786 u33 33) 35) u36 36)⟩,⟨(R (R Z2885 u40 40) u52 52),Z7399,(R (R Z2885 u40 40) u52 52),(R (R Z2885 u40 40) u52 52)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4004 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1216,Z5192,Z1216,Z1216⟩,⟨(R u44 Z2229 44),Z6710,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7696 u34 34),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z739,Z4504,Z739,Z739⟩,⟨(R u27 Z1399 27),(R Z5714 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u104 Z2470 104),Z6881,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3266⟩,⟨⟨Z898,(R (R Z4753 u8 8) u72 72),Z898,Z898⟩,⟨Z1547,Z6048,Z1547,Z1547⟩,⟨(R Z2722 u21 21),Z7070,(R Z2722 u21 21),(R Z2722 u21 21)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z935,(R (R Z4782 u8 8) u72 72),Z935,Z935⟩,⟨(R u91 Z1590 91),Z6122,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2778 u38 38),(R Z7118 u34 34),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3811,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R u85 Z1131 85),(R (R Z4888 u8 8) u72 72),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 (R u35 Z1969 35) 37),(R Z6455 u34 34),(R u37 (R u35 Z1969 35) 37),(R u37 (R u35 Z1969 35) 37)⟩,⟨(R u57 Z2916 57),(R Z7451 u34 34),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z608,Z4108,Z608,Z608⟩,⟨Z1254,(R Z5379 u36 36),Z1254,Z1254⟩,⟨(R u101 Z2322 101),Z6746,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3144 121)⟩,⟨⟨Z773,(R Z4580 u36 36),Z773,Z773⟩,⟨Z1476,Z5789,Z1476,Z1476⟩,⟨Z2577,Z6932,Z2577,Z2577⟩,Z3292⟩⟩,⟨⟨⟨Z35,Z3589,Z35,Z35⟩,⟨(R Z1011 u52 52),(R (R (R Z4803 u8 8) u36 36) u72 72),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1634,Z6167,Z1634,Z1634⟩,⟨Z2815,Z7295,Z2815,Z2815⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3837,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1158,(R Z5014 u36 36),Z1158,Z1158⟩,⟨(R u104 (R (R Z2060 u72 72) u102 102) 104),Z6526,(R u104 (R (R Z2060 u72 72) u102 102) 104),(R u104 (R (R Z2060 u72 72) u102 102) 104)⟩,⟨(R u121 Z2945 121),Z7521,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4300,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1348,Z5491,Z1348,Z1348⟩,⟨Z2404,Z6790,Z2404,Z2404⟩,Z3195⟩,⟨⟨Z807,Z4660,Z807,Z807⟩,⟨Z1511,Z5960,Z1511,Z1511⟩,⟨(R u116 Z2627 116),(R Z6972 u34 34),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3314⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3651,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u85 Z1069 85),(R (R Z4825 u8 8) u72 72),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨Z1655,Z6302,Z1655,Z1655⟩,⟨Z2854,Z7342,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z506 74),Z3884,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1193,Z5136,Z1193,Z1193⟩,⟨(R (R Z2164 u108 108) u110 110),(R Z6568 u34 34),(R (R Z2164 u108 108) u110 110),(R (R Z2164 u108 108) u110 110)⟩,⟨(R u121 Z2977 121),(R Z7649 u34 34),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4428,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1387 91),(R Z5588 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2435,(R Z6829 u34 34),Z2435,Z2435⟩,Z3241⟩,⟨⟨(R u1 Z840 1),Z4732,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1534,Z6021,Z1534,Z1534⟩,⟨(R u116 Z2692 116),Z7030,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3372⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3752,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1109,(R (R Z4857 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u116 (R u104 Z1856 104) 116),Z6348,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u116 Z2890 116),Z7408,(R u116 Z2890 116),(R u116 Z2890 116)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4020 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1225 u8 8),Z5291,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2236 44),Z6717,(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z3074 u52 52),Z7730,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z751,Z4520,Z751,Z751⟩,⟨(R u27 Z1403 27),Z5736,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2488,Z6887,Z2488,Z2488⟩,Z3270⟩,⟨⟨Z906,(R (R Z4761 u8 8) u72 72),Z906,Z906⟩,⟨Z1552,Z6060,Z1552,Z1552⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7079,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3551,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u91 Z964 91),(R (R Z4786 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1597 91),(R Z6130 u34 34),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2792,Z7127,Z2792,Z2792⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z3817,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1136,(R (R Z4898 u8 8) u72 72),Z1136,Z1136⟩,⟨(R u37 Z1973 37),Z6482,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2931 121),Z7482,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z630,Z4168,Z630,Z630⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5401,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6767,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3158⟩,⟨⟨Z777,Z4596,Z777,Z777⟩,⟨Z1483,Z5822,Z1483,Z1483⟩,⟨(R u116 Z2581 116),Z6941,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3298⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3602,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1022 116),(R (R Z4811 u8 8) u72 72),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1642,Z6248,Z1642,Z1642⟩,⟨Z2824,Z7304,Z2824,Z2824⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨(R u85 Z1176 85),Z5021,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u121 Z2093 121),Z6532,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2949 57),(R Z7530 u34 34),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z674,Z4328,Z674,Z674⟩,⟨Z1355,Z5509,Z1355,Z1355⟩,⟨Z2409,Z6795,Z2409,Z2409⟩,Z3206⟩,⟨⟨Z815,Z4680,Z815,Z815⟩,⟨Z1518,Z5972,Z1518,Z1518⟩,⟨(R u116 Z2677 116),Z6981,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3666,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1077 85),(R (R Z4836 u8 8) u72 72),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6309 u34 34),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2859,(R Z7357 u34 34),Z2859,Z2859⟩⟩,⟨⟨(R u74 Z510 74),Z3891,(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1202,Z5174,Z1202,Z1202⟩,⟨(R u44 (R u35 Z2179 35) 44),Z6684,(R u44 (R u35 Z2179 35) 44),(R u44 (R u35 Z2179 35) 44)⟩,⟨(R u121 Z2981 121),Z7680,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z711,Z4452,Z711,Z711⟩,⟨(R u91 Z1391 91),(R Z5609 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2441 44),Z6838,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3257⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R (R (R Z4741 u8 8) u36 36) u72 72),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1538,Z6028,Z1538,Z1538⟩,⟨(R u116 Z2696 116),Z7053,(R u116 Z2696 116),(R u116 Z2696 116)⟩,Z3378⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3756,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1113,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1113,Z1113⟩,⟨(R u37 Z1879 37),(R Z6362 u34 34),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u104 Z2895 104),(R Z7424 u34 34),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z560,(R (R Z4036 u8 8) u72 72),Z560,Z560⟩,⟨Z1231,Z5337,Z1231,Z1231⟩,⟨(R u44 Z2246 44),Z6726,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R Z3101 u108 108),(R Z7761 u34 34),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z755,Z4536,Z755,Z755⟩,⟨(R u91 Z1423 91),Z5750,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2537,Z6898,Z2537,Z2537⟩,Z3275⟩,⟨⟨Z910,(R (R Z4767 u8 8) u72 72),Z910,Z910⟩,⟨(R u27 Z1559 27),Z6084,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7084,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3568,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z973 91),(R (R Z4792 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1620,Z6150,Z1620,Z1620⟩,⟨(R Z2802 u102 102),(R Z7136 u34 34),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1140,(R (R Z4902 u8 8) u72 72),Z1140,Z1140⟩,⟨(R u104 (R u101 Z1988 101) 104),Z6488,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u121 Z2935 121),Z7501,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z643,Z4224,Z643,Z643⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5417,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6776,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3173⟩,⟨⟨Z796,Z4616,Z796,Z796⟩,⟨Z1500,Z5870,Z1500,Z1500⟩,⟨Z2585,Z6947,Z2585,Z2585⟩,Z3302⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3615,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u116 Z1028 116),(R (R Z4815 u8 8) u72 72),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1647,Z6276,Z1647,Z1647⟩,⟨Z2837,(R Z7310 u34 34),Z2837,Z2837⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3866,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1182,Z5033,Z1182,Z1182⟩,⟨(R u121 Z2106 121),(R Z6558 u34 34),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2953 57),Z7564,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z685,Z4356,Z685,Z685⟩,⟨(R u91 Z1378 91),Z5521,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2416,Z6804,Z2416,Z2416⟩,(R Z3210 u110 110)⟩,⟨⟨(R Z824 u72 72),Z4696,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1526,Z5986,Z1526,Z1526⟩,⟨(R u116 Z2684 116),Z6990,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3729,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R (R Z4846 u8 8) u72 72),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1759 u102 102),Z6330,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2874,Z7389,Z2874,Z2874⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z3988 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1208,Z5179,Z1208,Z1208⟩,⟨(R (R Z2221 u99 99) u108 108),Z6702,(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7687,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z726,Z4468,Z726,Z726⟩,⟨(R u27 Z1395 27),Z5660,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R Z6847 u34 34),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3262⟩,⟨⟨Z887,(R (R Z4747 u8 8) u72 72),Z887,Z887⟩,⟨Z1542,Z6040,Z1542,Z1542⟩,⟨Z2700,(R Z7058 u34 34),Z2700,Z2700⟩,Z3385⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3780,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u85 Z1123 85),(R (R Z4872 u8 8) u72 72),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u101 Z1894 101),Z6392,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u104 Z2899 104),Z7433,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u44 Z583 44),Z4056,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1238,Z5350,Z1238,Z1238⟩,⟨(R u46 (R u37 Z2281 37) 46),Z6732,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,⟨(R u57 Z3112 57),(R Z7768 u34 34),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z761,Z4552,Z761,Z761⟩,⟨(R u91 Z1427 91),(R Z5764 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2562 u34 34) u52 52),Z6918,(R (R Z2562 u34 34) u52 52),(R (R Z2562 u34 34) u52 52)⟩,Z3279⟩,⟨⟨Z924,(R (R Z4771 u8 8) u72 72),Z924,Z924⟩,⟨(R u27 Z1566 27),Z6094,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2762,Z7093,Z2762,Z2762⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3510,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z932,(R (R Z4777 u8 8) u72 72),Z932,Z932⟩,⟨(R u91 Z1584 91),Z6112,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2774 u38 38),Z7115,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z247,Z3792,Z247,Z247⟩,⟨(R u85 Z1128 85),(R (R Z4885 u8 8) u72 72),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1901 101),Z6452,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u116 (R u104 Z2904 104) 116),Z7443,(R u116 (R u104 Z2904 104) 116),(R u116 (R u104 Z2904 104) 116)⟩⟩,⟨⟨(R u74 Z602 74),Z4092,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R Z1251 u72 72),Z5371,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z2316 101),(R Z6738 u34 34),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 Z3138 121)⟩,⟨⟨Z770,(R Z4568 u36 36),Z770,Z770⟩,⟨(R Z1469 u21 21),(R Z5783 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u116 Z2570 116),Z6929,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3284⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3577,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z995,(R (R Z4798 u8 8) u72 72),Z995,Z995⟩,⟨Z1627,Z6164,Z1627,Z1627⟩,⟨Z2808,Z7171,Z2808,Z2808⟩⟩,⟨⟨Z326,Z3830,Z326,Z326⟩,⟨Z1155,Z4963,Z1155,Z1155⟩,⟨(R u104 Z2054 104),Z6522,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u121 Z2941 121),(R Z7512 u34 34),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4276 u36 36),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1344,Z5478,Z1344,Z1344⟩,⟨Z2398,Z6782,Z2398,Z2398⟩,Z3180⟩,⟨⟨(R Z803 u8 8),Z4636,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1507,Z5954,Z1507,Z1507⟩,⟨(R u35 Z2606 35),Z6957,(R u35 Z2606 35),(R u35 Z2606 35)⟩,Z3310⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3644,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u116 Z1034 116),(R (R Z4821 u8 8) u72 72),(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1652,Z6288,Z1652,Z1652⟩,⟨Z2850,Z7338,Z2850,Z2850⟩⟩,⟨⟨(R u74 Z498 74),Z3880,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u85 Z1188 85),(R Z5092 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u46 (R u44 Z2129 44) 46),(R Z6563 u34 34),(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u121 Z2974 121),Z7641,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z699,Z4408,Z699,Z699⟩,⟨(R u91 Z1383 91),Z5578,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2432,Z6826,Z2432,Z2432⟩,Z3237⟩,⟨⟨(R Z829 u72 72),Z4720,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1531,Z6012,Z1531,Z1531⟩,⟨(R u116 Z2689 116),(R Z7000 u34 34),(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3355⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3747,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1106,(R (R Z4854 u8 8) u72 72),Z1106,Z1106⟩,⟨(R (R u35 (R Z1787 u33 33) 35) u36 36),Z6342,(R (R u35 (R Z1787 u33 33) 35) u36 36),(R (R u35 (R Z1787 u33 33) 35) u36 36)⟩,⟨(R u116 Z2886 116),Z7400,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4008 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1219,Z5260,Z1219,Z1219⟩,⟨(R u44 Z2230 44),Z6713,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7724,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z744,Z4508,Z744,Z744⟩,⟨(R u27 Z1400 27),(R Z5715 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2471,Z6882,Z2471,Z2471⟩,Z3267⟩,⟨⟨Z901,(R (R Z4757 u8 8) u72 72),Z901,Z901⟩,⟨Z1548,Z6054,Z1548,Z1548⟩,⟨(R u101 Z2729 101),Z7071,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),(R (R Z4783 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1591 91),Z6124,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2779 u38 38),Z7123,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),Z3813,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1132,(R (R Z4889 u8 8) u72 72),Z1132,Z1132⟩,⟨(R u37 (R u35 Z1970 35) 37),(R Z6456 u34 34),(R u37 (R u35 Z1970 35) 37),(R u37 (R u35 Z1970 35) 37)⟩,⟨(R u57 Z2923 57),(R Z7452 u34 34),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z616 u108 108),Z4112,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5380 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2325 u110 110),Z6747,(R Z2325 u110 110),(R Z2325 u110 110)⟩,(R u121 Z3149 121)⟩,⟨⟨Z774,(R Z4584 u36 36),Z774,Z774⟩,⟨Z1477,Z5793,Z1477,Z1477⟩,⟨(R u116 Z2578 116),Z6934,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3293⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1013 u52 52),(R (R Z4806 u8 8) u72 72),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1635,Z6234,Z1635,Z1635⟩,⟨Z2817,Z7296,Z2817,Z2817⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3854,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1167,(R Z5017 u36 36),Z1167,Z1167⟩,⟨(R u104 (R (R Z2061 u72 72) u102 102) 104),Z6529,(R u104 (R (R Z2061 u72 72) u102 102) 104),(R u104 (R (R Z2061 u72 72) u102 102) 104)⟩,⟨Z2946,(R Z7526 u34 34),Z2946,Z2946⟩⟩,⟨⟨(R Z670 u69 69),Z4304,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u74 Z1350 74),Z5492,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2405,Z6791,Z2405,Z2405⟩,Z3199⟩,⟨⟨Z809,Z4664,Z809,Z809⟩,⟨Z1512,Z5966,Z1512,Z1512⟩,⟨(R Z2646 u99 99),Z6977,(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3315⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1070 85),(R (R Z4826 u8 8) u72 72),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1656,Z6304,Z1656,Z1656⟩,⟨Z2855,(R Z7343 u34 34),Z2855,Z2855⟩⟩,⟨⟨(R u74 Z507 74),Z3886,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1194,Z5146,Z1194,Z1194⟩,⟨Z2170,Z6678,Z2170,Z2170⟩,⟨(R u121 Z2978 121),(R Z7650 u34 34),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z705,Z4436,Z705,Z705⟩,⟨(R u91 Z1388 91),Z5601,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u46 (R u44 Z2436 44) 46),Z6834,(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3245⟩,⟨⟨(R u65 Z859 65),(R (R Z4735 u8 8) u72 72),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1535,Z6022,Z1535,Z1535⟩,⟨(R u116 Z2693 116),Z7034,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3373⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3753,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1110,(R (R Z4858 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u104 Z1857 104),Z6354,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u116 (R u104 Z2891 104) 116),Z7409,(R u116 (R u104 Z2891 104) 116),(R u116 (R u104 Z2891 104) 116)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4024 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1226 u8 8),Z5320,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2239 44),Z6719,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u116 Z3089 116),Z7731,(R u116 Z3089 116),(R u116 Z3089 116)⟩⟩,⟨⟨Z752,Z4524,Z752,Z752⟩,⟨(R u27 Z1404 27),Z5746,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u57 Z2490 57),Z6889,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3271⟩,⟨⟨Z907,(R (R Z4764 u8 8) u72 72),Z907,Z907⟩,⟨Z1553,(R Z6062 u34 34),Z1553,Z1553⟩,⟨(R u101 Z2738 101),Z7080,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3563,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),(R (R Z4787 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1598 91),(R Z6131 u34 34),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2794,(R Z7132 u34 34),Z2794,Z2794⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z3818,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1137,(R (R Z4899 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u37 Z1974 37),Z6484,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2932 121),Z7486,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z631,Z4176,Z631,Z631⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5402,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 (R Z2351 u38 38) 46),Z6768,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3160⟩,⟨⟨Z783,Z4600,Z783,Z783⟩,⟨(R u85 Z1487 85),Z5834,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u116 Z2582 116),Z6943,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3299⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3603,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u116 Z1025 116),(R (R Z4812 u8 8) u72 72),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1643,(R Z6254 u34 34),Z1643,Z1643⟩,⟨Z2829,Z7305,Z2829,Z2829⟩⟩,⟨⟨(R u1 Z417 1),Z3861,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u85 Z1177 85),Z5022,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u121 Z2096 121),(R Z6550 u34 34),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2950 57),Z7558,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u46 Z675 46),(R Z4332 u36 36),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u27 Z1364 27),Z5510,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2411,(R Z6796 u34 34),Z2411,Z2411⟩,(R Z3207 u110 110)⟩,⟨⟨Z816,Z4684,Z816,Z816⟩,⟨Z1521,Z5976,Z1521,Z1521⟩,⟨(R u116 Z2681 116),(R Z6982 u34 34),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3321⟩⟩,⟨⟨⟨(R u35 (R u1 Z101 1) 35),Z3668,(R u35 (R u1 Z101 1) 35),(R u35 (R u1 Z101 1) 35)⟩,⟨(R u85 Z1079 85),(R (R Z4838 u8 8) u72 72),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6310 u34 34),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2861,(R Z7359 u34 34),Z2861,Z2861⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z3976 u8 8) u72 72),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1203,Z5175,Z1203,Z1203⟩,⟨(R (R Z2217 u99 99) u108 108),Z6686,(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨(R u121 Z2982 121),Z7681,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u74 Z714 74),Z4456,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u91 Z1392 91),(R Z5615 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u44 Z2442 44),(R Z6843 u34 34),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3258⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R (R Z4743 u8 8) u72 72),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1539,Z6030,Z1539,Z1539⟩,⟨(R u116 Z2697 116),Z7054,(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3380⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3757,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1114,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1114,Z1114⟩,⟨(R u37 Z1880 37),(R Z6364 u34 34),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u116 Z2896 116),Z7429,(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨Z565,(R (R Z4040 u8 8) u72 72),Z565,Z565⟩,⟨Z1232,Z5338,Z1232,Z1232⟩,⟨(R u44 (R Z2249 u36 36) 44),Z6728,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨Z3105,(R Z7762 u34 34),Z3105,Z3105⟩⟩,⟨⟨Z758,Z4540,Z758,Z758⟩,⟨(R u91 Z1424 91),Z5751,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2541,Z6899,Z2541,Z2541⟩,Z3276⟩,⟨⟨Z920,(R (R Z4768 u8 8) u72 72),Z920,Z920⟩,⟨(R u27 Z1560 27),Z6090,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7085 u34 34),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z979 91),(R (R Z4793 u8 8) u72 72),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1621,Z6151,Z1621,Z1621⟩,⟨(R Z2803 u102 102),Z7164,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R Z321 u8 8),Z3824,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1141,(R (R Z4903 u8 8) u72 72),Z1141,Z1141⟩,⟨(R u101 Z1998 101),Z6490,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2936 121),(R Z7502 u34 34),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z648,Z4240,Z648,Z648⟩,⟨Z1307,Z5436,Z1307,Z1307⟩,⟨Z2382,Z6777,Z2382,Z2382⟩,(R u46 Z3174 46)⟩,⟨⟨(R Z798 u8 8),Z4621,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1501,Z5871,Z1501,Z1501⟩,⟨Z2586,Z6948,Z2586,Z2586⟩,Z3303⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3616,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1029,(R (R (R Z4816 u8 8) u36 36) u72 72),Z1029,Z1029⟩,⟨Z1648,Z6282,Z1648,Z1648⟩,⟨Z2839,Z7315,Z2839,Z2839⟩⟩,⟨⟨(R u74 Z486 74),Z3868,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1183,Z5039,Z1183,Z1183⟩,⟨(R u121 Z2109 121),(R Z6559 u34 34),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2954 57),Z7565,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u46 Z686 46),Z4360,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1379 91),Z5529,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2418,Z6805,Z2418,Z2418⟩,Z3211⟩,⟨⟨(R Z825 u72 72),Z4700,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1527,Z5988,Z1527,Z1527⟩,⟨(R u116 Z2685 116),Z6991,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3742,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4847 u8 8) u72 72),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1760 u102 102),Z6332,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2880 u40 40) u52 52),Z7390,(R (R Z2880 u40 40) u52 52),(R (R Z2880 u40 40) u52 52)⟩⟩,⟨⟨(R u27 Z528 27),(R (R Z3992 u8 8) u72 72),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1210,Z5188,Z1210,Z1210⟩,⟨(R u44 Z2224 44),Z6703,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7692 u34 34),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z728,Z4472,Z728,Z728⟩,⟨(R u27 Z1396 27),Z5662,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u46 Z2451 46),Z6875,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3263⟩,⟨⟨Z894,(R (R Z4748 u8 8) u72 72),Z894,Z894⟩,⟨Z1543,Z6042,Z1543,Z1543⟩,⟨(R u37 Z2703 37),Z7065,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3386⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3783,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u85 Z1124 85),(R (R Z4876 u8 8) u72 72),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z1895 101),Z6393,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2900,(R Z7434 u34 34),Z2900,Z2900⟩⟩,⟨⟨(R u44 Z585 44),Z4060,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1240,Z5352,Z1240,Z1240⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6733,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 Z3118 57),Z7846,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z764,(R Z4556 u36 36),Z764,Z764⟩,⟨(R u91 Z1428 91),(R Z5765 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2563 u52 52),Z6920,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3280⟩,⟨⟨Z925,(R (R Z4772 u8 8) u72 72),Z925,Z925⟩,⟨(R u27 Z1570 27),Z6096,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2764,Z7094,Z2764,Z2764⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3512,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z933,(R (R Z4780 u8 8) u72 72),Z933,Z933⟩,⟨(R u91 Z1585 91),Z6114,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R Z2776 u38 38),Z7116,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3806,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1129 85),(R (R Z4886 u8 8) u72 72),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u102 102),(R Z6453 u34 34),(R (R u101 (R Z1904 u69 69) 101) u102 102),(R (R u101 (R Z1904 u69 69) 101) u102 102)⟩,⟨(R u104 Z2905 104),(R Z7448 u34 34),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u74 Z603 74),Z4096,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R Z1252 u72 72),Z5372,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z2317 101),Z6743,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 Z3142 121)⟩,⟨⟨Z771,(R Z4572 u36 36),Z771,Z771⟩,⟨(R Z1473 u21 21),(R Z5784 u36 36),(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2573,Z6930,Z2573,Z2573⟩,Z3288⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3578,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1001,(R (R Z4799 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1628,Z6165,Z1628,Z1628⟩,⟨Z2811,Z7172,Z2811,Z2811⟩⟩,⟨⟨Z343,Z3833,Z343,Z343⟩,⟨Z1156,Z4988,Z1156,Z1156⟩,⟨(R u104 (R Z2058 u102 102) 104),Z6524,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩,⟨(R u121 Z2943 121),Z7517,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4280,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u74 Z1345 74),Z5488,(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2401,(R Z6783 u34 34),Z2401,Z2401⟩,Z3186⟩,⟨⟨Z804,Z4640,Z804,Z804⟩,⟨Z1509,Z5956,Z1509,Z1509⟩,⟨(R Z2616 u52 52),Z6958,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3311⟩⟩,⟨⟨⟨Z88,Z3645,Z88,Z88⟩,⟨(R u116 Z1035 116),(R (R Z4822 u8 8) u72 72),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1653,Z6294,Z1653,Z1653⟩,⟨Z2852,Z7340,Z2852,Z2852⟩⟩,⟨⟨(R u74 Z502 74),Z3881,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u85 Z1189 85),Z5094,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u74 Z2152 74),(R Z6564 u34 34),(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2975 121),Z7642,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z700,Z4412,Z700,Z700⟩,⟨(R u91 Z1384 91),Z5579,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2433,Z6827,Z2433,Z2433⟩,Z3239⟩,⟨⟨Z830,Z4724,Z830,Z830⟩,⟨Z1532,Z6018,Z1532,Z1532⟩,⟨(R u116 Z2690 116),Z7028,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3357⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3749,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1107,(R (R Z4855 u8 8) u72 72),Z1107,Z1107⟩,⟨(R (R u35 (R Z1788 u33 33) 35) u36 36),Z6344,(R (R u35 (R Z1788 u33 33) 35) u36 36),(R (R u35 (R Z1788 u33 33) 35) u36 36)⟩,⟨Z2887,(R Z7401 u34 34),Z2887,Z2887⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1222 u8 8),Z5287,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2233 44),Z6715,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7725,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z747,Z4512,Z747,Z747⟩,⟨(R u27 Z1401 27),Z5725,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2481 104),Z6883,(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3268⟩,⟨⟨Z904,(R (R Z4759 u8 8) u72 72),Z904,Z904⟩,⟨Z1549,Z6056,Z1549,Z1549⟩,⟨(R u101 Z2732 101),(R Z7072 u34 34),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u27 Z945 27),(R (R Z4784 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1592 91),Z6126,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2783,Z7125,Z2783,Z2783⟩⟩,⟨⟨Z290,Z3814,Z290,Z290⟩,⟨Z1133,(R (R Z4893 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u37 (R u35 Z1971 35) 37),Z6474,(R u37 (R u35 Z1971 35) 37),(R u37 (R u35 Z1971 35) 37)⟩,⟨(R u57 Z2929 57),Z7480,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z618,Z4140,Z618,Z618⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5381 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2332 46),Z6764,(R u46 Z2332 46),(R u46 Z2332 46)⟩,(R u121 Z3150 121)⟩,⟨⟨Z775,(R Z4588 u36 36),Z775,Z775⟩,⟨(R u85 Z1481 85),Z5799,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u116 Z2579 116),Z6935,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3296⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3593,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1016,(R (R Z4809 u8 8) u72 72),Z1016,Z1016⟩,⟨Z1640,Z6236,Z1640,Z1640⟩,⟨Z2819,(R Z7297 u34 34),Z2819,Z2819⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3858,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1168,(R Z5018 u36 36),Z1168,Z1168⟩,⟨(R u104 (R (R Z2063 u72 72) u102 102) 104),Z6530,(R u104 (R (R Z2063 u72 72) u102 102) 104),(R u104 (R (R Z2063 u72 72) u102 102) 104)⟩,⟨(R u57 Z2947 57),(R Z7528 u34 34),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z671,Z4308,Z671,Z671⟩,⟨(R u74 Z1352 74),Z5504,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨Z2406,Z6792,Z2406,Z2406⟩,Z3202⟩,⟨⟨Z810,Z4668,Z810,Z810⟩,⟨Z1513,Z5968,Z1513,Z1513⟩,⟨(R u116 Z2675 116),Z6979,(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3316⟩⟩,⟨⟨⟨(R u35 (R u1 Z92 1) 35),Z3663,(R u35 (R u1 Z92 1) 35),(R u35 (R u1 Z92 1) 35)⟩,⟨(R u85 Z1072 85),(R (R Z4827 u8 8) u72 72),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1657,Z6306,Z1657,Z1657⟩,⟨Z2856,Z7351,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z508 74),Z3887,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1199,(R Z5155 u36 36),Z1199,Z1199⟩,⟨(R u44 (R u35 Z2172 35) 44),Z6681,(R u44 (R u35 Z2172 35) 44),(R u44 (R u35 Z2172 35) 44)⟩,⟨(R u121 Z2979 121),(R Z7651 u34 34),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z708 74),Z4440,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨(R u91 Z1389 91),Z5605,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 Z2438 46),Z6836,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3247⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R (R Z4738 u8 8) u72 72),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1536,Z6024,Z1536,Z1536⟩,⟨(R u116 Z2694 116),Z7035,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3375⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3754,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1111,(R (R (R Z4860 u8 8) u36 36) u72 72),Z1111,Z1111⟩,⟨(R u116 Z1860 116),Z6356,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 Z2892 116),Z7410,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4028 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1227 u8 8),Z5327,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2242 44),Z6720,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u116 Z3093 116),Z7732,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z753,Z4528,Z753,Z753⟩,⟨(R u91 Z1421 91),Z5747,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2516 121),(R Z6891 u34 34),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3273⟩,⟨⟨Z908,(R (R Z4765 u8 8) u72 72),Z908,Z908⟩,⟨(R u27 Z1554 27),(R Z6064 u34 34),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u101 Z2740 101),Z7081,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z970 91),(R (R Z4788 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1606,(R Z6132 u34 34),Z1606,Z1606⟩,⟨Z2797,(R Z7134 u34 34),Z2797,Z2797⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z3820,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1138,(R (R Z4900 u8 8) u72 72),Z1138,Z1138⟩,⟨(R u104 (R u101 Z1986 101) 104),Z6485,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u121 Z2933 121),Z7487,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z640,Z4180,Z640,Z640⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5415,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 (R Z2353 u38 38) 46),(R Z6769 u34 34),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,(R u46 Z3166 46)⟩,⟨⟨Z789,Z4608,Z789,Z789⟩,⟨(R u85 Z1493 85),Z5848,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u116 Z2583 116),Z6944,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3300⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3613,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1026,(R (R Z4813 u8 8) u72 72),Z1026,Z1026⟩,⟨Z1644,(R Z6256 u34 34),Z1644,Z1644⟩,⟨Z2830,Z7306,Z2830,Z2830⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3862,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1178 85),Z5026,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u121 Z2100 121),(R Z6552 u34 34),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2951 57),Z7559,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u46 Z680 46),Z4344,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u27 Z1371 27),Z5518,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2412,Z6801,Z2412,Z2412⟩,(R Z3208 u110 110)⟩,⟨⟨Z819,Z4688,Z819,Z819⟩,⟨Z1524,Z5982,Z1524,Z1524⟩,⟨(R u116 Z2682 116),Z6987,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1083 85),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6311 u34 34),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2863,(R Z7360 u34 34),Z2863,Z2863⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z3980 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1205,Z5176,Z1205,Z1205⟩,⟨(R Z2219 u108 108),Z6688,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2998,Z7685,Z2998,Z2998⟩⟩,⟨⟨(R Z721 u110 110),Z4460,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R u91 Z1393 91),Z5625,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2445,(R Z6845 u34 34),Z2445,Z2445⟩,Z3259⟩,⟨⟨Z883,(R (R Z4744 u8 8) u72 72),Z883,Z883⟩,⟨Z1540,Z6032,Z1540,Z1540⟩,⟨(R u116 Z2698 116),Z7056,(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3382⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3763,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1115,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1115,Z1115⟩,⟨(R u37 Z1885 37),Z6382,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u116 (R u104 Z2897 104) 116),Z7431,(R u116 (R u104 Z2897 104) 116),(R u116 (R u104 Z2897 104) 116)⟩⟩,⟨⟨Z570,(R (R Z4044 u8 8) u72 72),Z570,Z570⟩,⟨Z1234,Z5340,Z1234,Z1234⟩,⟨Z2276,Z6729,Z2276,Z2276⟩,⟨(R u57 Z3106 57),(R Z7766 u34 34),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z759,Z4544,Z759,Z759⟩,⟨(R u91 Z1425 91),Z5752,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2548,Z6900,Z2548,Z2548⟩,Z3277⟩,⟨⟨Z921,(R (R Z4769 u8 8) u72 72),Z921,Z921⟩,⟨(R u27 Z1564 27),Z6092,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2753,Z7090,Z2753,Z2753⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3572,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),(R (R Z4795 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1622,Z6158,Z1622,Z1622⟩,⟨(R Z2804 u102 102),Z7165,(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R Z322 u8 8),Z3827,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1147,Z4906,Z1147,Z1147⟩,⟨(R u101 Z1999 101),Z6492,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2937 121),Z7507,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z654,Z4244,Z654,Z654⟩,⟨Z1329,Z5457,Z1329,Z1329⟩,⟨Z2388,Z6778,Z2388,Z2388⟩,(R u46 Z3175 46)⟩,⟨⟨(R Z799 u8 8),Z4624,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1502,Z5872,Z1502,Z1502⟩,⟨Z2587,(R Z6949 u34 34),Z2587,Z2587⟩,Z3304⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3619,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 Z1030 116),(R (R Z4818 u8 8) u72 72),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1649,Z6284,Z1649,Z1649⟩,⟨Z2840,Z7317,Z2840,Z2840⟩⟩,⟨⟨(R u74 Z488 74),Z3874,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1184,Z5040,Z1184,Z1184⟩,⟨Z2112,(R Z6560 u34 34),Z2112,Z2112⟩,⟨(R u57 Z2955 57),(R Z7633 u34 34),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u46 Z687 46),Z4364,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1380 91),Z5530,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2424,Z6818,Z2424,Z2424⟩,Z3219⟩,⟨⟨Z826,Z4704,Z826,Z826⟩,⟨Z1528,(R Z5990 u34 34),Z1528,Z1528⟩,⟨(R u116 Z2686 116),(R Z6996 u34 34),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3743,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R Z1761 u102 102),Z6338,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2881 u52 52),Z7395,(R Z2881 u52 52),(R Z2881 u52 52)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z3996 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1212,Z5190,Z1212,Z1212⟩,⟨(R u44 Z2226 44),Z6704,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7694 u34 34),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z729,(R Z4476 u36 36),Z729,Z729⟩,⟨(R u27 Z1397 27),(R Z5664 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u44 Z2454 44),Z6876,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3264⟩,⟨⟨Z896,(R (R Z4751 u8 8) u72 72),Z896,Z896⟩,⟨Z1544,Z6044,Z1544,Z1544⟩,⟨(R u37 Z2706 37),Z7066,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3388⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3784,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1125 85),(R (R Z4878 u8 8) u72 72),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u101 Z1896 101),Z6394,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u104 Z2901 104),Z7439,(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R u74 Z592 74),Z4072,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1242,Z5361,Z1242,Z1242⟩,⟨(R u46 (R u37 Z2285 37) 46),Z6734,(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u121 Z3132 121),Z7847,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z765,(R Z4557 u36 36),Z765,Z765⟩,⟨(R u91 Z1429 91),(R Z5767 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R Z2564 u34 34) u52 52),Z6921,(R (R Z2564 u34 34) u52 52),(R (R Z2564 u34 34) u52 52)⟩,Z3281⟩,⟨⟨Z927,(R (R Z4773 u8 8) u72 72),Z927,Z927⟩,⟨(R u27 Z1571 27),Z6098,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2766,Z7107,Z2766,Z2766⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z934,(R (R Z4781 u8 8) u72 72),Z934,Z934⟩,⟨(R u91 Z1586 91),Z6116,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2777 u38 38),Z7117,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3810,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1130 85),(R (R Z4887 u8 8) u72 72),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1958,(R Z6454 u34 34),Z1958,Z1958⟩,⟨(R u57 Z2915 57),(R Z7450 u34 34),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4100,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R Z1253 u72 72),(R Z5374 u36 36),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z2320 101),Z6745,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3143 121)⟩,⟨⟨Z772,(R Z4576 u36 36),Z772,Z772⟩,⟨(R u85 Z1475 85),(R Z5785 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2574,Z6931,Z2574,Z2574⟩,Z3291⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3579,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1003,(R (R Z4802 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1629,Z6166,Z1629,Z1629⟩,⟨Z2813,Z7293,Z2813,Z2813⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3835,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1157,(R Z5013 u36 36),Z1157,Z1157⟩,⟨(R u104 (R (R Z2059 u72 72) u102 102) 104),Z6525,(R u104 (R (R Z2059 u72 72) u102 102) 104),(R u104 (R (R Z2059 u72 72) u102 102) 104)⟩,⟨(R u121 Z2944 121),Z7519,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4284,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u74 Z1347 74),Z5490,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2403,Z6788,Z2403,Z2403⟩,Z3193⟩,⟨⟨Z806,Z4645,Z806,Z806⟩,⟨Z1510,Z5958,Z1510,Z1510⟩,⟨(R u116 Z2621 116),Z6971,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3312⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1036,(R (R Z4823 u8 8) u72 72),Z1036,Z1036⟩,⟨Z1654,Z6296,Z1654,Z1654⟩,⟨Z2853,Z7341,Z2853,Z2853⟩⟩,⟨⟨(R u74 Z504 74),Z3883,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u85 Z1190 85),Z5099,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u74 Z2163 74),(R Z6566 u34 34),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2976 121),(R Z7647 u34 34),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4420,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u91 Z1385 91),Z5584,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2434,Z6828,Z2434,Z2434⟩,Z3240⟩,⟨⟨(R u1 Z833 1),Z4728,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1533,Z6020,Z1533,Z1533⟩,⟨(R u116 Z2691 116),Z7029,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3359⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3750,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1108,(R (R Z4856 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u35 (R Z1791 u33 33) 35),Z6346,(R u35 (R Z1791 u33 33) 35),(R u35 (R Z1791 u33 33) 35)⟩,⟨(R u104 Z2888 104),Z7406,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4016 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1224 u8 8),Z5288,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2235 44),Z6716,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨Z3052,Z7726,Z3052,Z3052⟩⟩,⟨⟨Z749,(R Z4516 u36 36),Z749,Z749⟩,⟨(R u27 Z1402 27),Z5728,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R (R Z2484 u108 108) u110 110),Z6886,(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3269⟩,⟨⟨Z905,(R (R Z4760 u8 8) u72 72),Z905,Z905⟩,⟨Z1550,Z6058,Z1550,Z1550⟩,⟨(R u101 Z2734 101),Z7077,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u27 Z954 27),(R (R Z4785 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1596 91),(R Z6129 u34 34),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2790,Z7126,Z2790,Z2790⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z3816,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1134,(R (R Z4895 u8 8) u72 72),Z1134,Z1134⟩,⟨(R u37 Z1972 37),Z6476,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2930 121),Z7481,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z621,Z4148,Z621,Z621⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5400,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 Z2341 46),Z6765,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3155⟩,⟨⟨Z776,Z4592,Z776,Z776⟩,⟨(R u85 Z1482 85),Z5820,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u116 Z2580 116),(R Z6936 u34 34),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3297⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3596,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R (R Z4810 u8 8) u72 72),Z1018,Z1018⟩,⟨Z1641,Z6246,Z1641,Z1641⟩,⟨Z2821,Z7302,Z2821,Z2821⟩⟩,⟨⟨(R Z352 u69 69),Z3859,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1175 85),(R Z5019 u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u57 Z2067 57),Z6531,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2948 57),(R Z7529 u34 34),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z673,Z4312,Z673,Z673⟩,⟨(R u74 Z1353 74),Z5505,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2407,Z6794,Z2407,Z2407⟩,(R Z3205 u110 110)⟩,⟨⟨Z813,Z4672,Z813,Z813⟩,⟨Z1515,Z5970,Z1515,Z1515⟩,⟨(R u116 Z2676 116),Z6980,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3665,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1073 85),(R (R Z4834 u8 8) u72 72),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨Z1658,Z6308,Z1658,Z1658⟩,⟨Z2857,Z7352,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z509 74),Z3888,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1201,Z5168,Z1201,Z1201⟩,⟨(R u44 (R u35 Z2175 35) 44),Z6682,(R u44 (R u35 Z2175 35) 44),(R u44 (R u35 Z2175 35) 44)⟩,⟨(R u121 Z2980 121),Z7679,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u74 Z709 74),Z4448,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1390 91),Z5607,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 Z2439 46),Z6837,(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3251⟩,⟨⟨(R u65 Z866 65),(R (R Z4740 u8 8) u72 72),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1537,Z6026,Z1537,Z1537⟩,⟨(R u116 Z2695 116),Z7036,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3376⟩⟩,⟨⟨⟨Z177,Z3755,Z177,Z177⟩,⟨Z1112,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1112,Z1112⟩,⟨(R u116 (R u104 Z1863 104) 116),Z6358,(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u104 Z2893 104),Z7423,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4032 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1229,Z5329,Z1229,Z1229⟩,⟨(R u44 (R Z2245 u36 36) 44),(R Z6721 u34 34),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R u116 Z3096 116),(R Z7760 u34 34),(R u116 Z3096 116),(R u116 Z3096 116)⟩⟩,⟨⟨Z754,Z4532,Z754,Z754⟩,⟨(R u91 Z1422 91),Z5748,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2523 121),Z6896,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3274⟩,⟨⟨Z909,(R (R Z4766 u8 8) u72 72),Z909,Z909⟩,⟨(R u27 Z1558 27),Z6082,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7083,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3566,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z971 91),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1614,Z6149,Z1614,Z1614⟩,⟨(R Z2800 u102 102),(R Z7135 u34 34),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z3822,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1139,(R (R Z4901 u8 8) u72 72),Z1139,Z1139⟩,⟨(R u104 (R u101 Z1987 101) 104),Z6486,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u121 Z2934 121),Z7488,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z642,Z4184,Z642,Z642⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5416,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6774,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,(R u46 Z3172 46)⟩,⟨⟨Z793,Z4612,Z793,Z793⟩,⟨Z1496,Z5869,Z1496,Z1496⟩,⟨Z2584,Z6945,Z2584,Z2584⟩,Z3301⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3614,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,(R (R Z4814 u8 8) u72 72),Z1027,Z1027⟩,⟨Z1646,Z6274,Z1646,Z1646⟩,⟨Z2834,Z7308,Z2834,Z2834⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3864,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1180,Z5029,Z1180,Z1180⟩,⟨(R u121 Z2102 121),(R Z6557 u34 34),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2952 57),Z7560,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u46 Z681 46),Z4348,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u27 Z1377 27),Z5519,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2414,Z6803,Z2414,Z2414⟩,(R Z3209 u110 110)⟩,⟨⟨Z822,Z4692,Z822,Z822⟩,⟨Z1525,Z5984,Z1525,Z1525⟩,⟨(R u116 Z2683 116),Z6989,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3725,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4842 u8 8) u72 72),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1752,(R Z6312 u34 34),Z1752,Z1752⟩,⟨Z2868,(R Z7361 u34 34),Z2868,Z2868⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z3984 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1206,Z5177,Z1206,Z1206⟩,⟨(R (R Z2220 u99 99) u108 108),Z6701,(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7686,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z724,Z4464,Z724,Z724⟩,⟨Z1394,Z5636,Z1394,Z1394⟩,⟨(R u46 (R u44 Z2447 44) 46),(R Z6846 u34 34),(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3260⟩,⟨⟨Z885,(R (R Z4746 u8 8) u72 72),Z885,Z885⟩,⟨Z1541,Z6038,Z1541,Z1541⟩,⟨(R u116 Z2699 116),Z7057,(R u116 Z2699 116),(R u116 Z2699 116)⟩,Z3384⟩⟩,⟨⟨⟨Z191,Z3776,Z191,Z191⟩,⟨(R u85 Z1122 85),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z6390,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R u116 Z2898 116),Z7432,(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨(R u44 Z574 44),(R (R Z4048 u8 8) u72 72),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1236,Z5341,Z1236,Z1236⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6730,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 Z3110 57),(R Z7767 u34 34),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z760,Z4548,Z760,Z760⟩,⟨(R u91 Z1426 91),(R Z5761 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2559,Z6917,Z2559,Z2559⟩,Z3278⟩,⟨⟨Z922,(R (R Z4770 u8 8) u72 72),Z922,Z922⟩,⟨(R u27 Z1565 27),Z6093,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2755,Z7092,Z2755,Z2755⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3574,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z989,(R (R Z4796 u8 8) u72 72),Z989,Z989⟩,⟨Z1623,Z6160,Z1623,Z1623⟩,⟨(R Z2805 u102 102),Z7166,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R Z323 u8 8),Z3828,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1148,Z4957,Z1148,Z1148⟩,⟨(R u101 Z2000 101),(R Z6494 u34 34),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2939 121),Z7509,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z656,Z4248,Z656,Z656⟩,⟨(R Z1330 u10 10),(R Z5465 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2389,Z6779,Z2389,Z2389⟩,(R u46 Z3177 46)⟩,⟨⟨(R Z801 u8 8),Z4628,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1503,Z5907,Z1503,Z1503⟩,⟨Z2592,Z6954,Z2592,Z2592⟩,Z3306⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3620,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u116 Z1031 116),(R (R Z4819 u8 8) u72 72),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1650,Z6285,Z1650,Z1650⟩,⟨Z2841,Z7332,Z2841,Z2841⟩⟩,⟨⟨(R u74 Z496 74),Z3875,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 Z1186 85),Z5052,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z2117,(R Z6561 u34 34),Z2117,Z2117⟩,⟨(R u57 Z2956 57),Z7638,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u46 Z691 46),Z4368,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1381 91),Z5537,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2430,(R Z6819 u34 34),Z2430,Z2430⟩,Z3233⟩,⟨⟨(R Z827 u72 72),Z4712,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1529,(R Z5992 u34 34),Z1529,Z1529⟩,⟨(R u116 Z2687 116),(R Z6998 u34 34),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3352⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3745,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4851 u8 8) u72 72),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R Z1763 u102 102),Z6340,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2884 u40 40) u52 52),Z7397,(R (R Z2884 u40 40) u52 52),(R (R Z2884 u40 40) u52 52)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4000 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1214,Z5191,Z1214,Z1214⟩,⟨(R u44 Z2227 44),Z6706,(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7695 u34 34),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z733,Z4500,Z733,Z733⟩,⟨(R u27 Z1398 27),(R Z5713 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u104 Z2469 104),Z6877,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3265⟩,⟨⟨Z897,(R (R Z4752 u8 8) u72 72),Z897,Z897⟩,⟨Z1546,Z6046,Z1546,Z1546⟩,⟨(R u37 Z2708 37),Z7068,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3390⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3786,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1126 85),(R (R Z4882 u8 8) u72 72),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z1898 101),Z6398,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u116 (R u104 Z2902 104) 116),Z7441,(R u116 (R u104 Z2902 104) 116),(R u116 (R u104 Z2902 104) 116)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4084 u36 36),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R Z1248 u72 72),Z5368,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z2291 37),Z6736,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z7848,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z766,(R Z4560 u36 36),Z766,Z766⟩,⟨(R u91 Z1430 91),(R Z5771 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2567 u34 34) u52 52),(R Z6922 u34 34),(R (R Z2567 u34 34) u52 52),(R (R Z2567 u34 34) u52 52)⟩,Z3282⟩,⟨⟨Z930,(R (R (R Z4774 u8 8) u36 36) u72 72),Z930,Z930⟩,⟨(R u27 Z1572 27),Z6100,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2768,(R Z7108 u34 34),Z2768,Z2768⟩,Z3508⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31243 ok31243)
