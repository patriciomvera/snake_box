import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1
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
private def s9871 : Store4 := (node (node (node (node (node (lf 57349) (lf 12839492374438441811996) (lf 1144040762276560998) (lf 57349)) (node (lf 14429659287) (lf 909419) (lf 127556503011396) (lf 14429659287)) (node (lf 2007221) (lf 140203706269886) (lf 2007221) (lf 2007221)) (node (lf 13490495625) (lf 1135014318682636312) (lf 13490495625) (lf 13490495625))) (node (node (lf 4630585349) (lf 9371954918371161194702) (lf 1008911880251244574) (lf 4630585349)) (node (lf 6241361941) (lf 140203907735727) (lf 6241361941) (lf 6241361941)) (node (lf 12953526425) (lf 3326223) (lf 12953526425) (lf 12953526425)) (node (lf 1827023) (lf 1116999921246863400) (lf 1827023) (lf 1827023))) (node (node (lf 11208351879) (lf 1876195) (lf 1144046260170244168) (lf 11208351879)) (node (lf 15369412771) (lf 16712114405) (lf 15369412771) (lf 15369412771)) (node (lf 17114341567) (lf 3178821) (lf 17114341567) (lf 17114341567)) (node (lf 14430134419) (lf 125357413367908) (lf 14430134419) (lf 14430134419))) (node (node (lf 7600842271574514024582) (lf 66527500755045) (lf 127556503011396) (lf 7600842271574514024582)) (node (lf 1384489) (lf 17114816747) (lf 1384489) (lf 1384489)) (node (lf 56630687899719) (lf 3309929) (lf 56630687899719) (lf 56630687899719)) (node (lf 6376104027) (lf 1135017070347386952) (lf 6376104027) (lf 6376104027)))) (node (node (node (lf 1106053) (lf 121510733455517) (lf 1135043458626453624) (lf 1106053)) (node (lf 1253401) (lf 16980467941) (lf 1253401) (lf 1253401)) (node (lf 1564839) (lf 8389599329) (lf 1564839) (lf 1564839)) (node (lf 1695939) (lf 1035913685531148316) (lf 1695939) (lf 1695939))) (node (node (lf 13221568645) (lf 6510338141) (lf 1080973873006575656) (lf 13221568645)) (node (lf 2080595983) (lf 16175194345) (lf 2080595983) (lf 2080595983)) (node (lf 1414197357364863002) (lf 3277083) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 13893165199) (lf 1008913530592428078) (lf 13893165199) (lf 13893165199))) (node (node (lf 9740205143286557491204) (lf 1876165) (lf 122054918258696) (lf 9740205143286557491204)) (node (lf 98967322116228) (lf 16980549845) (lf 98967322116228) (lf 98967322116228)) (node (lf 12953567416) (lf 3162439) (lf 12953567416) (lf 12953567416)) (node (lf 121510330785941) (lf 136352327884920) (lf 121510330785941) (lf 121510330785941))) (node (node (lf 10403094675) (lf 57731273269289) (lf 1802332) (lf 10403094675)) (node (lf 385039) (lf 16980599005) (lf 385039) (lf 385039)) (node (lf 8486430125394151096454) (lf 3482023) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14832853203) (lf 1035951072684589152) (lf 14832853203) (lf 14832853203)))) (node (node (node (lf 1335431) (lf 1135030266232520860) (lf 864778000074522648) (lf 1335431)) (node (lf 101165338624136) (lf 16913400042) (lf 101165338624136) (lf 101165338624136)) (node (lf 1515577) (lf 3211529) (lf 1515577) (lf 1515577)) (node (lf 1925259) (lf 131951999672350) (lf 1925259) (lf 1925259))) (node (node (lf 1105927) (lf 15101321437) (lf 1144046258022760488) (lf 1105927)) (node (lf 122606218076303) (lf 2007251) (lf 122606218076303) (lf 122606218076303)) (node (lf 16980123829) (lf 3277089) (lf 16980123829) (lf 16980123829)) (node (lf 16175079625) (lf 107215270084660) (lf 16175079625) (lf 16175079625))) (node (node (lf 7379454317793297612932) (lf 128108608643271) (lf 1163278) (lf 7379454317793297612932)) (node (lf 125356406489220) (lf 136905574121656) (lf 125356406489220) (lf 125356406489220)) (node (lf 1630403) (lf 3342667) (lf 1630403) (lf 1630403)) (node (lf 1098995421161226388) (lf 139650862768254) (lf 1098995421161226388) (lf 1098995421161226388))) (node (node (lf 83418980732527781374738436) (lf 132506789404901) (lf 127558113624156) (lf 83418980732527781374738436)) (node (lf 130854635823270) (lf 2072821) (lf 130854635823270) (lf 130854635823270)) (node (lf 40136939708425) (lf 3187075) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846151899) (lf 1144037463741677664) (lf 16846151899) (lf 16846151899)))) (node (node (node (lf 1597603) (lf 105785658228184424664121374) (lf 864778000342958108) (lf 1597603)) (node (lf 1286173) (lf 13503516619794991923246) (lf 1286173) (lf 1286173)) (node (lf 8120639513) (lf 3211535) (lf 8120639513) (lf 8120639513)) (node (lf 7449862223) (lf 1008913530189774888) (lf 7449862223) (lf 7449862223))) (node (node (lf 10134560903) (lf 15504007331) (lf 131954818678856) (lf 10134560903)) (node (lf 6509797401) (lf 8121131109) (lf 6509797401) (lf 6509797401)) (node (lf 8523341883) (lf 3473717) (lf 8523341883) (lf 8523341883)) (node (lf 131956429406408) (lf 1135014320561684532) (lf 131956429406408) (lf 131956429406408))) (node (node (lf 1215997190170861574) (lf 1071984270166999206) (lf 127553281785876) (lf 1215997190170861574)) (node (lf 15503532199) (lf 8523833403) (lf 15503532199) (lf 15503532199)) (node (lf 11953868501719538221060) (lf 3162463) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 122060220809366) (lf 1035937878545055816) (lf 122060220809366) (lf 122060220809366))) (node (node (lf 6641530511650192507012) (lf 136904835899561) (lf 8560172033800502018062) (lf 6641530511650192507012)) (node (lf 169332575764533) (lf 8523735135) (lf 169332575764533) (lf 169332575764533)) (node (lf 15638012103) (lf 878294296514854936) (lf 15638012103) (lf 15638012103)) (node (lf 12839492374438441861204) (lf 1135032463510175844) (lf 12839492374438441861204) (lf 12839492374438441861204))))) (node (node (node (node (lf 155655) (lf 123709890978005) (lf 136355549569144) (lf 155655)) (node (lf 14429642899) (lf 1958123) (lf 8781695121958818873412) (lf 14429642899)) (node (lf 1396149973103722518) (lf 8523849849) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15638012041) (lf 756690508633669660) (lf 15638012041) (lf 15638012041))) (node (node (lf 4630683653) (lf 8265145767599913156766) (lf 1080962877890134056) (lf 4630683653)) (node (lf 10537361557) (lf 9372026984762366017742) (lf 10537361557) (lf 10537361557)) (node (lf 16711688377) (lf 3195157) (lf 16711688377) (lf 16711688377)) (node (lf 1958095) (lf 1135014319756378152) (lf 1958095) (lf 1958095))) (node (node (lf 13355835527) (lf 1908965) (lf 1117024664419237990) (lf 13355835527)) (node (lf 15369412777) (lf 16712114389) (lf 15369412777) (lf 15369412777)) (node (lf 17114325179) (lf 3260741) (lf 17114325179) (lf 17114325179)) (node (lf 14698569875) (lf 126456924995686) (lf 14698569875) (lf 14698569875))) (node (node (lf 1171593) (lf 57731273498697) (lf 130855037943876) (lf 1171593)) (node (lf 7046766601) (lf 17114816731) (lf 7046766601) (lf 7046766601)) (node (lf 98531217785703672605851654) (lf 3211631) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6241869851) (lf 1144024269602144328) (lf 6241869851) (lf 6241869851)))) (node (node (node (lf 1138821) (lf 123709890928797) (lf 1144050657881211000) (lf 1138821)) (node (lf 1677893641) (lf 16980517093) (lf 1677893641) (lf 1677893641)) (node (lf 1564823) (lf 3318163) (lf 1564823) (lf 1564823)) (node (lf 1794255) (lf 131951865454620) (lf 1794255) (lf 1794255))) (node (node (lf 1220741) (lf 6510338141) (lf 1080980470076440616) (lf 1220741)) (node (lf 6375596059) (lf 1974511) (lf 6375596059) (lf 6375596059)) (node (lf 12953542813) (lf 3326235) (lf 12953542813) (lf 12953542813)) (node (lf 16040845519) (lf 131954482987054) (lf 16040845519) (lf 16040845519))) (node (node (lf 9740205152082650513412) (lf 1892455) (lf 107761266884616) (lf 9740205152082650513412)) (node (lf 125356406538402) (lf 16980549813) (lf 125356406538402) (lf 125356406538402)) (node (lf 565315) (lf 3227975) (lf 565315) (lf 565315)) (node (lf 134705007206549) (lf 136352529645688) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 14161191059) (lf 66527500738633) (lf 1818718) (lf 14161191059)) (node (lf 909359) (lf 2072827) (lf 909359) (lf 909359)) (node (lf 8486466157489704943750) (lf 3252619) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16846135515) (lf 131956429316192) (lf 16846135515) (lf 16846135515)))) (node (node (node (lf 1597575) (lf 1135028616763703452) (lf 1008911879848591384) (lf 1597575)) (node (lf 10404368998033204142098) (lf 16913350884) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639449) (lf 3260681) (lf 3825639449) (lf 3825639449)) (node (lf 1053962173398139018) (lf 878297596123529256) (lf 1053962173398139018) (lf 1053962173398139018))) (node (node (lf 1006706695) (lf 15101313244) (lf 131954281660462) (lf 1006706695)) (node (lf 2080612377) (lf 1859795) (lf 2080612377) (lf 2080612377)) (node (lf 16980123805) (lf 3457321) (lf 16980123805) (lf 16980123805)) (node (lf 1843401) (lf 954870335466537012) (lf 1843401) (lf 1843401))) (node (node (lf 1171595) (lf 131407277777095) (lf 127552879132686) (lf 1171595)) (node (lf 125356406538372) (lf 16712106168) (lf 125356406538372) (lf 125356406538372)) (node (lf 1728707) (lf 3178845) (lf 1728707) (lf 1728707)) (node (lf 1098999269653250196) (lf 139651064529022) (lf 1098999269653250196) (lf 1098999269653250196))) (node (node (lf 86321931657363) (lf 136905372803303) (lf 127558247841886) (lf 86321931657363)) (node (lf 130853629116558) (lf 16980549853) (lf 130853629116558) (lf 130853629116558)) (node (lf 57729259986953) (lf 3219847) (lf 57729259986953) (lf 57729259986953)) (node (lf 14967070875) (lf 1035953271707844708) (lf 14967070875) (lf 14967070875)))) (node (node (node (lf 7158066364012550996100) (lf 123710025195735) (lf 1080956280014962716) (lf 7158066364012550996100)) (node (lf 1946378261) (lf 13503584176538449985582) (lf 1946378261) (lf 1946378261)) (node (lf 12953526453) (lf 3244303) (lf 12953526453) (lf 12953526453)) (node (lf 6375989263) (lf 1026927928699289640) (lf 6375989263) (lf 6375989263))) (node (node (lf 11208302727) (lf 8634112179769926238370) (lf 1080990367828721736) (lf 11208302727)) (node (lf 158336117096476) (lf 8121131061) (lf 158336117096476) (lf 158336117096476)) (node (lf 4228243487) (lf 3359031) (lf 4228243487) (lf 4228243487)) (node (lf 14430150867) (lf 109964250579016) (lf 14430150867) (lf 14430150867))) (node (node (lf 1216014782356905990) (lf 1044962122311188646) (lf 1261594) (lf 1216014782356905990)) (node (lf 15503515811) (lf 17114833147) (lf 15503515811) (lf 15503515811)) (node (lf 11953940559313576148996) (lf 3211615) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 118211594469526) (lf 131954818244680) (lf 118211594469526) (lf 118211594469526))) (node (node (lf 7822230218758660702340) (lf 136905372803273) (lf 122055320911886) (lf 7822230218758660702340)) (node (lf 1387172460663054356) (lf 140204511707358) (lf 1387172460663054356) (lf 1387172460663054356)) (node (lf 13490512009) (lf 107215269855256) (lf 13490512009) (lf 13490512009)) (node (lf 12839366271999406669852) (lf 131956831969382) (lf 12839366271999406669852) (lf 12839366271999406669852))))) (node (node (node (node (lf 548871) (lf 139103322218715) (lf 138554572824700) (lf 548871)) (node (lf 14429708439) (lf 1925347) (lf 14429708439) (lf 14429708439)) (node (lf 1515687) (lf 8523849825) (lf 1515687) (lf 1515687)) (node (lf 745551) (lf 783712106397941788) (lf 745551) (lf 745551))) (node (node (lf 10000343173) (lf 9371954918371161129118) (lf 1080966176425066536) (lf 10000343173)) (node (lf 14832345243) (lf 8855513644349823500462) (lf 14832345243) (lf 14832345243)) (node (lf 16711622825) (lf 3277077) (lf 16711622825) (lf 16711622825)) (node (lf 1695887) (lf 1144021519011135528) (lf 1695887) (lf 1695887))) (node (node (lf 1122313) (lf 15638241477) (lf 1114120) (lf 1122313)) (node (lf 15369314437) (lf 16712114357) (lf 15369314437) (lf 15369314437)) (node (lf 17114325167) (lf 3293509) (lf 17114325167) (lf 17114325167)) (node (lf 1744981) (lf 16107700363) (lf 1744981) (lf 1744981))) (node (node (lf 1163400) (lf 66527500755017) (lf 1622086) (lf 1163400)) (node (lf 10920940896786378440712) (lf 17114816699) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 127008023044231) (lf 3285391) (lf 127008023044231) (lf 127008023044231)) (node (lf 6376087579) (lf 131955624009812) (lf 6376087579) (lf 6376087579)))) (node (node (node (lf 1335429) (lf 1135030266232520916) (lf 1144052856904466556) (lf 1335429)) (node (lf 84122707067016) (lf 138554573144292) (lf 84122707067016) (lf 84122707067016)) (node (lf 1368215) (lf 3383707) (lf 1368215) (lf 1368215)) (node (lf 1925315) (lf 1116978478823964700) (lf 1925315) (lf 1925315))) (node (node (lf 13221666949) (lf 794719) (lf 1080990365681238056) (lf 13221666949)) (node (lf 6375596047) (lf 1974505) (lf 6375596047) (lf 6375596047)) (node (lf 16980123835) (lf 3178785) (lf 16980123835) (lf 16980123835)) (node (lf 14966972559) (lf 1116999921649516590) (lf 14966972559) (lf 14966972559))) (node (node (lf 9740205152083657170950) (lf 61029942616135) (lf 120955406614536) (lf 9740205152083657170950)) (node (lf 125355601182852) (lf 1693419988130267192) (lf 125355601182852) (lf 125355601182852)) (node (lf 581699) (lf 3293511) (lf 581699) (lf 581699)) (node (lf 1098999269653364932) (lf 138551351140476) (lf 1098999269653364932) (lf 1098999269653364932))) (node (node (lf 46732801155093) (lf 66527500509225) (lf 1900648) (lf 46732801155093)) (node (lf 7449468943) (lf 16980599005) (lf 7449468943) (lf 7449468943)) (node (lf 1646665) (lf 3375481) (lf 1646665) (lf 1646665)) (node (lf 14832853147) (lf 1117015865977405536) (lf 14832853147) (lf 14832853147)))) (node (node (node (lf 1335443) (lf 105785658228184424664186958) (lf 1080980469002698776) (lf 1335443)) (node (lf 8043492070650799079562) (lf 16913400036) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639541) (lf 3326217) (lf 8120639541) (lf 8120639541)) (node (lf 7449731143) (lf 878300894658461736) (lf 7449731143) (lf 7449731143))) (node (node (lf 4764803079) (lf 15504023779) (lf 1080973873409228846) (lf 4764803079)) (node (lf 6509813789) (lf 137455329886418) (lf 6509813789) (lf 6509813789)) (node (lf 16980025501) (lf 3375413) (lf 16980025501) (lf 16980025501)) (node (lf 1974473) (lf 1026927929504596020) (lf 1974473) (lf 1974473))) (node (node (lf 1269899) (lf 131407143526599) (lf 1212436) (lf 1269899)) (node (lf 6912548903) (lf 136905574121656) (lf 6912548903) (lf 6912548903)) (node (lf 1859779) (lf 3277149) (lf 1859779) (lf 1859779)) (node (lf 1761367) (lf 1008916280780783688) (lf 1761367) (lf 1761367))) (node (node (lf 86321931657349) (lf 136905372803301) (lf 130857453863016) (lf 86321931657349)) (node (lf 130854635823246) (lf 2072797) (lf 130854635823246) (lf 130854635823246)) (node (lf 57729259970569) (lf 3416479) (lf 57729259970569) (lf 57729259970569)) (node (lf 14698569883) (lf 131956697751652) (lf 14698569883) (lf 14698569883)))) (node (node (node (lf 1089541) (lf 123710025162911) (lf 1008911880117026844) (lf 1089541)) (node (lf 6241361947) (lf 140203907735783) (lf 6241361947) (lf 6241361947)) (node (lf 16711622837) (lf 3260687) (lf 16711622837) (lf 16711622837)) (node (lf 7449731087) (lf 1035935127954047016) (lf 7449731087) (lf 7449731087))) (node (node (lf 13355786375) (lf 1876069) (lf 1117024662405972040) (lf 13355786375)) (node (lf 158336117080088) (lf 7852564533) (lf 158336117080088) (lf 158336117080088)) (node (lf 12953575599) (lf 3359035) (lf 12953575599) (lf 12953575599)) (node (lf 14698586323) (lf 116561320345684) (lf 14698586323) (lf 14698586323))) (node (node (lf 1216014783430647814) (lf 1071983720075411622) (lf 108864805060676) (lf 1216014783430647814)) (node (lf 15503581351) (lf 16980599019) (lf 15503581351) (lf 15503581351)) (node (lf 11953940565910645915652) (lf 3277151) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 122060220711062) (lf 131954818703432) (lf 122060220711062) (lf 122060220711062))) (node (node (lf 7822230220957683957892) (lf 136905372803241) (lf 122056126218266) (lf 7822230220957683957892)) (node (lf 1515701) (lf 140204511707326) (lf 1515701) (lf 1515701)) (node (lf 128106595147913) (lf 900827138058944536) (lf 128106595147913) (lf 128106595147913)) (node (lf 12839492374438441861148) (lf 1117019164512288870) (lf 12839492374438441861148) (lf 12839492374438441861148))))) (node (node (node (node (lf 548883) (lf 139103053766869) (lf 139654084452478) (lf 548883)) (node (lf 14429642887) (lf 2056427) (lf 14429642887) (lf 14429642887)) (node (lf 1515671) (lf 8523817057) (lf 1515671) (lf 1515671)) (node (lf 1486246157188972610) (lf 105563586387996) (lf 1486246157188972610) (lf 1486246157188972610))) (node (node (lf 1122437) (lf 1843297) (lf 131954281611304) (lf 1122437)) (node (lf 14832345237) (lf 9372026984762365821102) (lf 14832345237) (lf 14832345237)) (node (lf 16711622809) (lf 3195163) (lf 16711622809) (lf 16711622809)) (node (lf 16040714439) (lf 105564794347566) (lf 16040714439) (lf 16040714439))) (node (node (lf 40134926082057) (lf 2007269) (lf 120955406614536) (lf 40134926082057)) (node (lf 15369412741) (lf 16980549861) (lf 15369412741) (lf 15369412741)) (node (lf 17114325151) (lf 3342661) (lf 17114325151) (lf 17114325151)) (node (lf 51132995510293) (lf 16107724992) (lf 51132995510293) (lf 51132995510293))) (node (node (lf 1812111379) (lf 66527500754985) (lf 127556637229126) (lf 1812111379)) (node (lf 1433647) (lf 2072701) (lf 1433647) (lf 1433647)) (node (lf 7896134315035445444742) (lf 3309935) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967087323) (lf 1117009268907638868) (lf 14967087323) (lf 14967087323)))) (node (node (node (lf 1597573) (lf 1008927827197329564) (lf 864776900562878488) (lf 1597573)) (node (lf 101165338640532) (lf 16108044516) (lf 101165338640532) (lf 101165338640532)) (node (lf 104465954029718) (lf 3178761) (lf 104465954029718) (lf 104465954029718)) (node (lf 1925339) (lf 878294296917508126) (lf 1925339) (lf 1925339))) (node (node (lf 1613957) (lf 794717) (lf 1117024660258488360) (lf 1613957)) (node (lf 87421577519247) (lf 2007267) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953493661) (lf 3211553) (lf 12953493661) (lf 12953493661)) (node (lf 16040714383) (lf 1135014320159031342) (lf 16040714383) (lf 16040714383))) (node (node (lf 9740205152083657170948) (lf 131407277777123) (lf 122054918258696) (lf 9740205152083657170948)) (node (lf 1026919682362589316) (lf 16712106216) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1614019) (lf 3195211) (lf 1614019) (lf 1614019)) (node (lf 990909030104334484) (lf 138551552901244) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 46732801187861) (lf 13282128667113555558440) (lf 1949806) (lf 46732801187861)) (node (lf 7449468943) (lf 16980549853) (lf 7449468943) (lf 7449468943)) (node (lf 57729259987013) (lf 3408249) (lf 57729259987013) (lf 57729259987013)) (node (lf 14967070931) (lf 1135030264486920288) (lf 14967070931) (lf 14967070931)))) (node (node (node (lf 1597587) (lf 105784551419033653416149022) (lf 1144046256949018648) (lf 1597587)) (node (lf 8043618172539877081226) (lf 1957999) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 8120639529) (lf 3162383) (lf 8120639529) (lf 8120639529)) (node (lf 5302181903) (lf 107215269986344) (lf 5302181903) (lf 5302181903))) (node (node (lf 4764852231) (lf 15772475619) (lf 1080981569990737966) (lf 4764852231)) (node (lf 6509813785) (lf 2007157) (lf 6509813785) (lf 6509813785)) (node (lf 105565599989916) (lf 3391797) (lf 105565599989916) (lf 105565599989916)) (node (lf 1974497) (lf 131954483036212) (lf 1974497) (lf 1974497))) (node (node (lf 1171471) (lf 1071984270166999238) (lf 120956211920916) (lf 1171471)) (node (lf 6912598055) (lf 16712007864) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 3342685) (lf 55531042054213) (lf 55531042054213)) (node (lf 122609976631495) (lf 1026930679290298440) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 117108257235077) (lf 132506789388457) (lf 84671925010446) (lf 117108257235077)) (node (lf 385065) (lf 2089087) (lf 385065) (lf 385065)) (node (lf 13490512069) (lf 3383707) (lf 13490512069) (lf 13490512069)) (node (lf 16846119067) (lf 1117018065000661092) (lf 16846119067) (lf 16846119067)))) (node (node (node (lf 1409359877) (lf 140202833862815) (lf 1144046257217454108) (lf 1409359877)) (node (lf 51129237069845) (lf 132507192058031) (lf 51129237069845) (lf 51129237069845)) (node (lf 12953526441) (lf 3293455) (lf 12953526441) (lf 12953526441)) (node (lf 1695943) (lf 131954482937896) (lf 1695943) (lf 1695943))) (node (node (lf 10134610055) (lf 15638241507) (lf 1135039060915486792) (lf 10134610055)) (node (lf 1859747) (lf 16980582645) (lf 1859747) (lf 1859747)) (node (lf 12953575583) (lf 3350935) (lf 12953575583) (lf 12953575583)) (node (lf 14698602707) (lf 123158390112352) (lf 14698602707) (lf 14698602707))) (node (node (lf 1216014783430770703) (lf 1908841) (lf 1605700) (lf 1216014783430770703)) (node (lf 8486285992611741450374) (lf 16980599003) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026930679425286276) (lf 3318163) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1794139) (lf 1117002671837872200) (lf 1794139) (lf 1794139))) (node (node (lf 2080579607) (lf 136904835670185) (lf 8560181070686570725444) (lf 2080579607)) (node (lf 1482901) (lf 140204511576254) (lf 1482901) (lf 1482901)) (node (lf 15638012101) (lf 1026927927625547800) (lf 15638012101) (lf 15638012101)) (node (lf 12839492372788973043740) (lf 1135033563021803622) (lf 12839492372788973043740) (lf 12839492372788973043740))))))
set_option maxRecDepth 524288 in
private def p9871 : Prog := (q (q (ReplayFast.packedGroup 6 0x11b211fc0bd06b608620ddc2f5037505fe176823e825710f421d82670851025e0958096821b00f40bd817e811f0434082808e8427063c10942a5846210e214fc2f50525085617c821485370b1416982c1019d07ee0218166837707b40528210830b038c0c24187830e0cac19d418783c6071c04f81fa8113061c1b140818376020403c407b811201ea001c0210116121c0e380a100050a662438361053101c60858070849f0934140824e85330274010808b00ce124213ec279003508ee0f0822b0142071c11d424f81d60a62049c0c7012505760c782928077066401d400d81fe003208ac09d0651012e0cd804a8047008c0ae4101822a040209cc11505b104a609c812883030a941514029830200a2122c037032e0a6c24a40cd848603320c8c12705a505fe0cf8166826b054c1e8404181360102098c17f048a00ba018c19b006104be0b9824e824b09f40924101857603e207ec1230915016604e805881d30274234405d833a0172061c34901fa040416980ff08aa015422d80c3026204d417a8469013e0e1a061c05308a203a40c882930186090c120846d06d60a7c097832e853f0e341c28383053e099c1c4436b81fe115402a809b08b50d2607f845500aa116c0c88291026a0bd41c5809f08d10cbe1e2836b09460e9a18dc0ad08f90bce05480ab08f50ad617a829085370c6c127423f85e60ad202ec05d063e034c14d4011802202440b44163832a08fc0b1432d833e05ec12ac03d02d108d611a8256830b00d40b9848d0692093a02cc0a901760cbc19680bd00ea017c02c818506ed028e0518342842f091c12082b4809702b402541f9835e010c12a8168806307841988075045612a40568031042d058e01a816282b305640ecc35503f102160dd808503b10c3e1218294802b00ac00a80d08603010c0d48166843f087c0a38300809700cc187804a86cb00cc0254039807201421abc0ed095d0cee0f1836483ff0d540ff432b86560d5a16ec15906aa07ea064c0c9019a09d419d429f853e037412c425385ba0b7c0c9417d82fa00f412942d985760b32094c2d902510d36141829086730b6c17f42b1855a06e20d5c1ab032509be126826f05620d32199c33306710d7e0c7828e861f0d7c187405b8152016a1e4c1e3030d0d1e14182a6868702c41e44325806e065c02d4217842e07540b3420f81da017a065c19d092501c608680f080070d0c1a383250196000c03840498422083c16482dd0569000e00180488083019c02044878046121a250c035003e05cc12783490941030606084a906420d5a257c0a9033a017c256c29901a60c7a255c15707810d9e0e484a683b707040ed40c184560d9a049c0c10035010605581e5012500fe01f8041021d093e0ca824e8653078c054832901250c560a883148953066c056805a85df0bbc0e5821286bb0a0c02a835c8943022c0244253834e094a18ac28306290b1616284a0894f0a1c14282b4894b0c4415a8287032502fe02981af05520a0c12180be8943047416942e9849200ba172c16306360b9205fc0bf051a0bbc1748311094a0ad2248c1c700e1121e0e3815886e70b9c146437185060aa4147436783c207ea1a4c349061d0d96033809f01250d7e03a805a86530ca418e805a86bb06ac248423b86a607ea05fc0bf04750d460f0835082bb071c0ae424f849a058a11fc29901a60d3211dc23f049e08ea1acc1a9008601821a7c0ed05c9094e12981688617052c185433f857612820acc14b02b105760a5815c82b7052c0ad4163829a058a195c33f06550c8619f8320830f0dcc0c3433186e20d620c3c34f030d0b960cb8486805300a40af427983820b9204bc055012d05ae0a8816a80c3014c030409580aa02520b3c15102cd08ee0aa823a82bf053c0af40db84f2036a193c36506b90c560d38192862307ac18840d386be0d9a01dc2f9053500e601c803b021d032e19f8314801b034c00680ca862307a415a40bd86e60c9a03dc0bd00020c441984015802a01ea252c153032500be0a7802f02bd0f2602a83c886ab0d541b283428873079c107432385c60bfa189c10501e10c461b28312809f06dc0d98438809b01c4188837306450006027800100990f460aa82b4879b0d9419843c980d207cc04a430b8616056a194c36506510dde001809285cb020c0ec414382860b921b5c3c9079a0c0c1e84317862e0dc4187435186a2061a13dc27b05ad0b5613e82d48697042c0a4427f84fe049218dc34b06d60c6a19ec3770679127e06c825a81f7127c07d44a1822a1282152c14505490da616d82fa86670da419944a380a60a840794117822e0aec250c2cd01f2127e186836e86eb05040a4433b858a04741684337846a096a186c375066d0b9617282fe82070c3419d810288af027422b40f585b60bf2079c0f3021203d21b0c343064b0d9419243458376074211cc1bb03b1036e16082d48123036c11c8258811b0244083808c86170d1413782b186160d820e9c12305ad05a60a88168824b049416b41cf839e0ac40e942d5824a0b5224ec2c1059d12360b9848c89370a0c0c9449983de0ad224bc2ab05060a3a24ac037092703b402e449183e6064a247c2ad051d123601a804a89170afc1694489824205221a4c3710691121e01b805c80eb0dc418b407380e601d400d448581b20962040c08103b1) (q (ReplayFast.packedGroup 6 0x36c03f83c107860dec08980c502ae098c1de82c305aa0e5c06a8046819f0b1405bc0f5079501fe06483c10026049c0c883bd02ae09ec1dd4017802e0bdc03f80de802f0b14087811d002e02dc0098019001e08fc08883dd04fe033a08ec405060a0faa087c0b701ef048c00c800f024a0a6a05bc2f70026043c00b83c7077a03240d883c102ae0eea00ec27100f1005e0a7800f02a6005c0c882c3016e03dc08e801c81b709cc03c40c981b6032207bc14f02a6082c07b411187ea055c1f2410f87a60f3c18283be81eb03d41e340f78586073206fc403080e0c0c20240cd873203dc1d4407f836e048203cc15502a2059a030c15502a2041408f825b0265007603c81d0802704ac066813d0286053c241801308f203b41d5815108fe00dc18d83af036e0a0400e83a8802701fc0708151019a055412b8013003204f406f8143029e120c088818900c2017409f831b021e048c07583ab075e0eb418481b7075104f6088813d06260b3a090c12103020fc418183ee83030c1c184840c82431024205830507d9033603f80e10199044603f80e1078e0c6c1e780c90221033600c800f019904461e580f5861206dc1df40f182320b32063c14701e901fe0c080c7030201fc18d818d052209dc134407f863606040a1815502a20e8c1cf82a903720e841818309074a0e640a0821f071e0dd408281110242046c12e8379072a0e7409c836d00fe03c41c941b983020e7c0c68275052506ae1cf811f078d06060a1814f090105660ac83a082870c6c0a14167853a095a0acc0f70759050e0a8825f02aa050c0ac8167030206ac155825683570ff41ff826d06120f640d883e88303059c0ac814304be06041fe83c307fe0e74181811f06ea10020c0c15502a2060412b41a782aa05441f9849f073506060aa8151093e0a741d083a306060e920b3c25f02aa05440b3825b020a0b5a0b3c25f0286074c1e1415984be050c0aa815107f6096c082810902920f1a0a1c15906360634148413585b604d2081c14302060f5a0a1c2630285059608d837482b30aac0a7815108ba093423140c98032003c064414384c20f7a099c40307f6099c1cf412d87d6101418484028257063418d828e820306dc1ee40c7855a0f1a062c3bb036a0f1a037c4ab077900ce071803280bb041c1a5401d860a0172005c24308d90026004816d05ea00ac00e824904860b9c037847108b211840e380c5001611ca037c00b025a0bd40c0802b08aa00240b6802b004e007417381c7018a01bc22440c583c208a40ac400b801e002c144813280130a2c0628101018e090412182890012050c12b82bf0255050e0d180dd81ba0cdc1514101801e002c144810102670bbc0d08253042d040608082f50056092412182e7047a050a004c00b00120a240b2819f0265050e113847108b2118423981e1038e0764011410185ea00ac1248243051608f4080847108b2118401181db03720d04229819f034601d4233834f08e904de0ff80228203090c144828b057e0314121828b020104ce1538166825307c410b4101825606e40cf81a30469012e071804a818f040416d80c7001e002c1208289058e085c17783690252077c1728311028604cc09b41818056009c121844700de11c2099c09902da0074144828b025a11a4235822903f904b601580270492090c225806f090104a60d18192820304a416d824104860a241458101042d04a6144800f00160b6c177821682030da4080800f0016068c0c983230212096c0c04101801600240d38167037e0c52037c2eb05120a2c15a80c501c6031c1208243058e01bc09984230836109c09682d1084a10bc0808335067a04a4218814103560ce2094c457025106ae007800b05fa0b040d5406f8516038c0628289056a031c2118249039e10ac037841b026704cc21342a785be0bb2108c11f06e902c60f981ad016106f60de81cc81cb079c108403f807e0182023c047057a039206bc12306e901fe06b807e81bb0a8c06e82a684270bd415a82e9042505e6156819f02f206e218dc2eb05e204d2147c2ab052107f6148828f05ce08f40fe431785060aac15f409583e60252179c1a1032501ae035802b014e03fc0e4807c85df06840f7819285db06fc10b42e9831e0bbc1b340cb82ee0ba2019c03306ca0c5c06542d182460b42172c141064506461618190859b0ae4166413b833e05ec0dc410384ca0fda03fc13b00fe040a109c21305690b3e09e814885830b8c24c4269831a0a4a095c26902560994136842c84d304ac2218269085d0a8615080f0818302840604197806e065c16042bf859e127415f828c841f02b410742e185c20bea16cc2ab037106be02981af09350776179831b08ed05960a8819f0325021e13c801b02ca021c0ee41638502058a112c2e10449076e0d281b88107020c0ed4049831e0122169c2e103250b0615382a301ce092c17241fd82b60d540fe4163849a03ac0b142bb85460604191420f833a083a112c2a1028a0bf2058c0b1044909f611881e705ea029c108425981520c9211fc12305820b4a072c0f9066603920b4c249005102de16182d2816b010c0d48168816702d405b80b3083902d620980b5081d07ee02181a902a2014c0fd801104f9079611b8258825f02c40304035806a04ba055c0ab0082079411f429f894e0a7a0b7c46502de) (ReplayFast.packedGroup 6 0x7600e80c2800b00dc0024027803a009a01ec03d0009006600c8004804b0074012800480b307ec0024057817e0012009c01d0025015603f800480a702d4002405181460012026c3010009012e00e806c808f0d64002404383f2001201fc343000900e600e8046806b06a4002402f834a0012016c043000900a613780348047125c237813108da00a4222802308aa00bc25080388047125c237813108da00a4222802d02be05dc011400f80e20014083810b015e00fa000c45b01120002001c005039e018c0468445018a117c23484550006013400780890829003e00e8005008607cc04581b7001e08940584045800a018c2224041812202cc21080b9082100f602981a5008d00e60bb8464806f069402980f0806701140464027828a004a012c1ad0125007602980048037027c066401980a6021a002c00508a1001e17c8199045a02aa002c00500ae006c003846e80230acc1578241053d00160028007803205a40644005800e11bc02b846b01da001423682ad002205e41138065021a01640eb845b00aa036425382f1061d004602b800708d60014236846f01e60a0423282ad01da067402b8011003a10d40c18064803b119401b814d055a06840b68161056210dc10e808300b610cc00e845a80230674020400588de097c025845f007211bc0198445000e11ac0d080270502097c076819d02f6095401e800508b6015406c80110049012e0198169088900ce01980b708be032c2324023816e1192003c46f000e117c107813101960c7c236846501a601e2003c19d041e0a040114005809600140038114809702a41e480f4808303bc14084ad069d009614281e5090a023c028401988be0094064801902f60434155807300c2116c10d821d01520e4418a40258082017c222846b08da0084012804a80bf006403380c68083006402b817d00c900c602a81a303da0a0c0234019808200c4232845b0152096418e83cd003211a404e80ba803309f400c404180e600c60d1846b08ca066c056828305560c9418e8327006211a40f0822b04320bdc0cb816d04660182018c01905560352011c32102960d4200cc45f01ca115400c806700e611a4067845a8033008c0338019034600c200cc2ab0506113c22680ad045602840f0805f003100c6235846908ca05ec0184023804600dc23580f7018211a2011c05703460a0c06d81dd064a0c6405e846b0082116a00cc1c706820d4c01180190401039602280c8806300c411d40dd859206f206dc05503da011a063c2ab046604ea00fc1a103ce08c400f40918166106203ac0dd05fe0244084833680cf0a0c15582b480bf066c15580750662017c10c80e705ee019a035c0a700d605fc0634011833e05ec01e801081b3068407c409783ea07dc10b835e80b70f2418c805a8123063c06d4079832a093a033c1a3068d00060718067000100ce01081750065006e234801b00c901261ed80f10881006e00d803b84860ab404b401b88a2009c14b816908be00ec086832d007a05ec1258281003500ee236803988ca05bc122401b80360d5c02a845a8037024400d8079038208c40f38091001e079411b81050212036402480390076023a063c23101c9007e15280e505920d1400f404d888a117c0b88464803f007c111402588be05d4222401f818e0882008c0110049000600f804d000103e60f9804681ef11540e3846881eb0c6402f408184f2020403e40f185c20bec1718046802f07840a58199002d03ae0c781eb03d2085c14640df887a1104181843e81b7062c15d40d784860dc206ac0a7042503460f781288187051c009406f818601ba034c1d7042d00960128068819f08bc0548186819b071c09b40bb845e02ea00ac0ff0029032602b806480d30154034801a818b11a422f81c708a9025e17a8294812b072c1b34093850e07c4023408b835a04ba044c08b08a9021e0f381ad008d003e00782f280ff003c0d74079801e021a039c00f06b901be007809280db003c2524047801e064a01dc00f00e5006e007801a803b07cc04b8094803308f41b94017850203ac044803a8027003c19182d305fd003e009831b018a005c18d8047080a06d406b800f002f0c6c00b400f803a033403680190222003a036c079003b011c2028019801e01bc0238019003a01e41ff840904ca01b40b283b880db01e40238211022e0e8a00cc06f008e0504244800f00320e0420483f9023201fc15c836f061a059407c83b8803301bc0a08489001e04d406682b70596036c00c80c902ae03540678139023201b407d40c9867e0eca037c00f01920f3c066807900dd032617380c48033097c136801880f30b1c09a401980f20322007c3bb01be03c400c800f026a0b1c16580d081e3037c08083d507c60c1c07e83de81bf011c1f040db87ce0f7c0ab83f681ab0df40ab837e819f0b1c16583b4819b0b2409a40c98206069c1ec826b07f9031602383ce802f011c00b840c816f05cc0b1407f84d603c2030c1a305b1011e173804700fe0184096812104220dd408281410542056418480cc80c302dc0d880c5008e005c03f84070282052408d81ab076e045c12f8060816f06dc05b80c580fe100a05bc1b707ba011c00b84070282052408d81ab076e09b408b407f808e048c00b807f06ea101a03fc0f7008f005c00983d3019e0ec405b83c70192))) (q (ReplayFast.packedGroup 4 0x8c22f801708d5001e002846f0046117c010800108d208f4005815b0052038c1a0846506160cc4125803503aa002423581e1000d00260128068800f06641148214800b0004234802308be0aac02a828303be035c04b8037092e116c17382df0012017c11e821701a2006c03081c308d61154016804500de01f4114802100b602640fe400180ce008c22f8045004211bc01d846d030a1194002800105ea00441068311048e0572002c2310046117c0178045000a004c013801d0282011c2328171009d00160d981b7008a0014011845f00aa015c18b820508da05d406f4005846211ac237800505f2001c02281b7011200cc20b4007846211ac23782f9000a008c22f802f008a06dc0d9804902ea05c4053846d08ca107c029804d04a200aa000c02f000200c40078003037608e40d9804c800300bc22d8001040608c401c805508d60254237800708a900060bc804508da071401780010392072c04a804b007a00641048207003e010c02c804d00ee08e4042805d0081007e01e81b501d50006011845f02ea116c22a809b0001000e011805100e6000c052801e805700ac07f8099010200fc03580e908b501860c58074803f008c00f402981c600a200dc1e30035017e10380dc806b00b401a816a80b705d4236403785560d32011c2490045) (q (ReplayFast.packedGroup 1 0x119400282f1094e075c02640018046117c010800108d2001c002800308b608bc04e829903c60b7422a81c5001a0054070807a800b0014237800108d2) (ReplayFast.packedGroup 0 0x22802308be00040b6805b02e2090c156830f091e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9871 : (runProg 5 (evenMask 217) (s9871,get4 s9871 0) p9871).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h24 h38 h44 h56 h70 h72 h80 h85 h102 h104 h108 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u18 := (R u24 (R u22 (R u21 Z1096 21) 22) 24)
  have u30 := (R u24 (R u22 (R u21 Z1097 21) 22) 24)
  have u6 := (R u24 (R u22 (R u21 Z1098 21) 22) 24)
  have u54 := (R u24 (R u22 (R u21 Z1099 21) 22) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6073 u6 6) u44 44) u70 70) u108 108)
  have u89 := (R (R (R (R Z6074 u6 6) u44 44) u70 70) u108 108)
  have u59 := (R (R (R (R Z6075 u6 6) u44 44) u70 70) u108 108)
  have u123 := (R (R (R (R Z6076 u6 6) u44 44) u70 70) u108 108)
  have u82 := (R (R (R (R (R Z6952 u6 6) u18 18) u44 44) u70 70) u108 108)
  have u94 := (R (R (R (R (R Z6985 u6 6) u30 30) u44 44) u70 70) u108 108)
  have u118 := (R (R (R (R (R Z7019 u6 6) u44 44) u54 54) u70 70) u108 108)
  have u64 := (R (R (R (R (R Z7021 u6 6) u44 44) u70 70) u108 108) u128 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u32 := (R u64 (R u24 (R u16 Z1626 16) 24) 64)
  have good : Claims4 f s9871 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z2355 u38 38),Z4708,(R u1 Z3 1)⟩,⟨(R u91 Z548 91),(R u37 (R u21 Z2716 21) 37),(R (R Z7750 u44 44) u108 108),(R u91 Z548 91)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R (R Z3262 u123 123) u128 128),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨(R u104 Z1857 104),Z4116,(R u104 Z1857 104),(R u104 Z1857 104)⟩⟩,⟨⟨(R u1 Z39 1),Z2429,(R Z5261 u32 32),(R u1 Z39 1)⟩,⟨(R u16 Z684 16),Z2841,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u91 Z1426 91),Z3390,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u104 (R u101 Z1986 101) 104),Z4304,(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩⟩,⟨⟨(R u65 Z126 65),(R u118 (R u82 Z2574 82) 118),(R Z5785 u56 56),(R u65 Z126 65)⟩,⟨(R u82 Z918 82),(R u121 Z2974 121),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u91 Z1586 91),Z3632,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u121 Z2106 121),(R Z4532 u32 32),(R u121 Z2106 121),(R u121 Z2106 121)⟩⟩,⟨⟨Z352,Z2649,(R (R Z6997 u6 6) u70 70),Z352⟩,⟨Z989,(R u121 Z3142 121),Z989,Z989⟩,⟨Z1773,Z3799,Z1773,Z1773⟩,⟨(R u37 Z2278 37),Z4584,(R u37 Z2278 37),(R u37 Z2278 37)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2362,Z4724,(R u65 Z19 65)⟩,⟨Z565,(R u118 Z2784 118),Z565,Z565⟩,⟨(R u91 Z1387 91),(R u64 Z3276 64),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z1894 101),Z4170,(R u101 Z1894 101),(R u101 Z1894 101)⟩⟩,⟨⟨(R u65 Z65 65),(R u64 Z2438 64),(R Z5378 u56 56),(R u65 Z65 65)⟩,⟨(R u16 Z726 16),(R u118 Z2886 118),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1470 u25 25) u30 30),Z3446,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u101 Z1997 101),Z4396,(R u101 Z1997 101),(R u101 Z1997 101)⟩⟩,⟨⟨(R Z163 u8 8),(R u118 (R u82 Z2586 82) 118),(R (R Z6726 u6 6) u70 70),(R Z163 u8 8)⟩,⟨(R (R u82 Z930 82) u86 86),(R u121 Z2978 121),(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z3642,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨Z2150,(R Z4542 u32 32),Z2150,Z2150⟩⟩,⟨⟨(R u65 Z437 65),Z2657,(R (R (R (R Z7016 u6 6) u44 44) u70 70) u108 108),(R u65 Z437 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R u118 Z3192 118),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z1814,Z3830,Z1814,Z1814⟩,⟨(R u101 Z2307 101),Z4656,(R u101 Z2307 101),(R u101 Z2307 101)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2379 u102 102),(R Z4926 u32 32),(R u65 Z26 65)⟩,⟨(R (R Z617 u80 80) u108 108),(R u118 (R (R Z2803 u86 86) u102 102) 118),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1394,Z3352,Z1394,Z1394⟩,⟨(R u101 Z1903 101),(R Z4238 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩⟩,⟨⟨Z88,(R u104 Z2463 104),(R Z5414 u56 56),Z88⟩,⟨Z765,(R u121 Z2933 121),Z765,Z765⟩,⟨(R u94 Z1539 94),Z3472,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u104 Z2054 104),(R Z4428 u32 32),(R u104 Z2054 104),(R u104 Z2054 104)⟩⟩,⟨⟨Z191,Z2623,(R (R (R (R Z6894 u6 6) u44 44) u70 70) u108 108),Z191⟩,⟨(R (R u82 Z934 82) u86 86),(R (R Z3100 u123 123) u128 128),(R (R u82 Z934 82) u86 86),(R (R u82 Z934 82) u86 86)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z3670,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2167 u108 108),(R Z4550 u32 32),(R Z2167 u108 108),(R Z2167 u108 108)⟩⟩,⟨⟨Z481,Z2674,(R (R Z7023 u6 6) u70 70),Z481⟩,⟨(R (R Z1196 u85 85) u88 88),(R u118 (R u94 Z3202 94) 118),(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨Z1822,Z3866,Z1822,Z1822⟩,⟨(R u101 Z2316 101),Z4672,(R u101 Z2316 101),(R u101 Z2316 101)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z2406,(R Z5062 u32 32),(R u65 Z33 65)⟩,⟨Z671,(R Z2829 u56 56),Z671,Z671⟩,⟨(R u27 Z1404 27),Z3384,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z1972 37),Z4288,(R u37 Z1972 37),(R u37 Z1972 37)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z2529 121),(R (R Z5713 u32 32) u56 56),(R u65 Z116 65)⟩,⟨(R u16 Z790 16),(R u57 Z2948 57),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u27 Z1566 27),Z3568,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u104 (R Z2058 u102 102) 104),Z4464,(R u104 (R Z2058 u102 102) 104),(R u104 (R Z2058 u102 102) 104)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z2642 u123 123),(R (R Z6913 u6 6) u70 70),(R (R Z321 u5 5) u8 8)⟩,⟨(R u91 Z971 91),(R u57 Z3118 57),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1734 u38 38),Z3750,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2219 u108 108) u123 123),Z4572,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩⟩,⟨⟨Z506,Z2688,Z7133,Z506⟩,⟨(R (R (R Z1329 u18 18) u25 25) u30 30),(R u64 Z3219 64),(R (R (R Z1329 u18 18) u25 25) u30 30),(R (R (R Z1329 u18 18) u25 25) u30 30)⟩,⟨(R u104 Z1850 104),Z4060,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2350 u38 38),Z4688,(R Z2350 u38 38),(R Z2350 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2356,(R Z4712 u56 56),(R u1 Z9 1)⟩,⟨(R u91 Z554 91),(R u118 (R u101 Z2729 101) 118),Z7764,(R u91 Z554 91)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R u64 Z3265 64),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R u104 Z1863 104),Z4126,(R u104 Z1863 104),(R u104 Z1863 104)⟩⟩,⟨⟨(R u1 Z44 1),Z2430,(R Z5348 u56 56),(R u1 Z44 1)⟩,⟨(R u94 Z703 94),Z2853,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u91 Z1427 91),Z3413,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u104 (R u101 Z1987 101) 104),Z4308,(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩⟩,⟨⟨(R u65 Z127 65),(R u118 (R u82 Z2580 82) 118),(R Z5863 u56 56),(R u65 Z127 65)⟩,⟨(R u82 Z924 82),(R u121 Z2975 121),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u91 Z1592 91),Z3637,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 Z2109 121),(R Z4536 u32 32),(R u121 Z2109 121),(R u121 Z2109 121)⟩⟩,⟨⟨(R u104 (R u72 Z386 72) 104),Z2650,(R (R Z6999 u6 6) u70 70),(R u104 (R u72 Z386 72) 104)⟩,⟨(R u24 Z1008 24),(R u121 Z3143 121),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1788,Z3820,Z1788,Z1788⟩,⟨(R u37 Z2285 37),Z4588,(R u37 Z2285 37),(R u37 Z2285 37)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z2368,Z4728,(R u65 Z20 65)⟩,⟨(R u16 Z576 16),(R u118 Z2790 118),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u91 Z1388 91),Z3326,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z1895 101),(R Z4174 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩⟩,⟨⟨(R u82 (R u65 Z69 65) 82),(R u16 Z2439 16),(R Z5386 u56 56),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u16 Z728 16),(R u118 (R u104 Z2888 104) 118),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u94 Z1529 94),Z3449,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u101 Z1998 101),(R Z4408 u56 56),(R u101 Z1998 101),(R u101 Z1998 101)⟩⟩,⟨⟨(R Z164 u8 8),Z2594,(R (R Z6841 u44 44) u108 108),(R Z164 u8 8)⟩,⟨(R (R u82 Z931 82) u86 86),(R u121 Z2979 121),(R (R u82 Z931 82) u86 86),(R (R u82 Z931 82) u86 86)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z3645,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2162,(R Z4544 u32 32),Z2162,Z2162⟩⟩,⟨⟨(R u65 Z441 65),Z2661,(R (R (R (R Z7017 u6 6) u44 44) u70 70) u108 108),(R u65 Z441 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R u118 (R u94 Z3193 94) 118),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z1817,Z3854,Z1817,Z1817⟩,⟨(R u101 Z2310 101),(R Z4660 u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2380 u102 102),(R Z5005 u32 32),(R u65 Z27 65)⟩,⟨(R Z640 u5 5),(R u118 (R (R Z2804 u86 86) u102 102) 118),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1397 27),Z3355,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R (R u101 Z1904 101) u102 102),Z4260,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩⟩,⟨⟨(R u1 Z89 1),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z5538 u32 32) u56 56),(R u1 Z89 1)⟩,⟨(R u16 Z778 16),(R u121 Z2942 121),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u94 Z1542 94),Z3512,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u104 (R u72 Z2055 72) 104),Z4436,(R u104 (R u72 Z2055 72) 104),(R u104 (R u72 Z2055 72) 104)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z2626,(R (R Z6897 u6 6) u70 70),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R u82 Z935 82) u86 86),(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R u82 Z935 82) u86 86),(R (R u82 Z935 82) u86 86)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z3742,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2169 u108 108),(R Z4552 u32 32),(R Z2169 u108 108),(R Z2169 u108 108)⟩⟩,⟨⟨Z486,Z2678,(R (R Z7027 u6 6) u70 70),Z486⟩,⟨(R (R Z1197 u85 85) u88 88),(R u94 Z3203 94),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z1828,Z3868,Z1828,Z1828⟩,⟨(R u101 Z2317 101),Z4676,(R u101 Z2317 101),(R u101 Z2317 101)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2409,(R Z5084 u56 56),(R u65 Z34 65)⟩,⟨(R u16 Z672 16),(R Z2830 u56 56),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨(R u91 Z1421 91),Z3385,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z1973 37),Z4292,(R u37 Z1973 37),(R u37 Z1973 37)⟩⟩,⟨⟨(R u65 Z117 65),Z2537,(R Z5779 u56 56),(R u65 Z117 65)⟩,⟨(R (R u16 (R Z801 u8 8) 16) u32 32),(R u57 Z2950 57),(R (R u16 (R Z801 u8 8) 16) u32 32),(R (R u16 (R Z801 u8 8) 16) u32 32)⟩,⟨(R u27 Z1570 27),Z3572,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2093 121),(R Z4516 u32 32),(R u121 Z2093 121),(R u121 Z2093 121)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z2644 u123 123),(R (R (R (R Z6925 u6 6) u44 44) u70 70) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R u91 Z977 91),(R u121 Z3132 121),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1735 u38 38),Z3752,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2220 u108 108) u123 123),(R Z4574 u56 56),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩⟩,⟨⟨Z509,Z2690,(R (R Z7153 u44 44) u108 108),Z509⟩,⟨(R (R Z1330 u25 25) u30 30),(R (R Z3258 u123 123) u128 128),(R (R Z1330 u25 25) u30 30),(R (R Z1330 u25 25) u30 30)⟩,⟨(R u104 Z1851 104),(R Z4080 u32 32),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2351 u38 38),(R Z4696 u56 56),(R Z2351 u38 38),(R Z2351 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2358,(R Z4716 u56 56),(R u1 Z11 1)⟩,⟨(R u91 Z557 91),(R u118 (R u101 Z2732 101) 118),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1380 91),(R u64 Z3267 64),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z1879 37),Z4134,(R u37 Z1879 37),(R u37 Z1879 37)⟩⟩,⟨⟨(R u65 Z63 65),Z2432,(R Z5359 u56 56),(R u65 Z63 65)⟩,⟨(R u94 Z707 94),Z2855,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1429 91),Z3417,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u104 (R u101 Z1988 101) 104),Z4312,(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩⟩,⟨⟨Z141,(R u82 Z2583 82),(R (R (R (R Z6724 u6 6) u44 44) u70 70) u108 108),Z141⟩,⟨(R u82 Z925 82),(R u121 Z2976 121),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u91 Z1597 91),Z3639,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2117,(R (R Z4538 u32 32) u56 56),Z2117,Z2117⟩⟩,⟨⟨(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88),Z2655,(R (R (R (R Z7002 u6 6) u44 44) u70 70) u108 108),(R (R (R u72 (R Z400 u70 70) 72) u80 80) u88 88)⟩,⟨(R Z1013 u18 18),(R u121 Z3144 121),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1811,Z3823,Z1811,Z1811⟩,⟨(R u37 Z2291 37),(R Z4608 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z2376 u102 102),Z4732,(R u65 Z22 65)⟩,⟨(R (R Z613 u80 80) u108 108),(R u118 (R Z2800 u102 102) 118),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u91 Z1390 91),Z3341,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z1899 101),Z4178,(R u101 Z1899 101),(R u101 Z1899 101)⟩⟩,⟨⟨(R u65 Z70 65),(R u64 (R u16 Z2445 16) 64),(R Z5408 u56 56),(R u65 Z70 65)⟩,⟨(R u16 Z733 16),(R u118 (R u104 Z2897 104) 118),(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u94 Z1530 94),Z3469,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u101 Z1999 101),Z4412,(R u101 Z1999 101),(R u101 Z1999 101)⟩⟩,⟨⟨(R Z166 u8 8),Z2600,(R (R Z6863 u44 44) u108 108),(R Z166 u8 8)⟩,⟨(R (R u82 Z932 82) u86 86),(R (R Z3076 u44 44) u59 59),(R (R u82 Z932 82) u86 86),(R (R u82 Z932 82) u86 86)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z3649,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2164 u108 108),(R Z4546 u32 32),(R Z2164 u108 108),(R Z2164 u108 108)⟩⟩,⟨⟨Z475,Z2667,(R (R (R (R Z7018 u6 6) u44 44) u70 70) u108 108),Z475⟩,⟨(R u24 Z1158 24),(R u94 Z3194 94),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1818,Z3858,Z1818,Z1818⟩,⟨(R u101 Z2311 101),Z4664,(R u101 Z2311 101),(R u101 Z2311 101)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z2403,(R Z5025 u56 56),(R u65 Z31 65)⟩,⟨Z666,(R u118 (R (R Z2805 u86 86) u102 102) 118),Z666,Z666⟩,⟨(R u27 Z1398 27),Z3359,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z1970 37),Z4264,(R u37 Z1970 37),(R u37 Z1970 37)⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z2516 121),(R Z5547 u56 56),(R u1 Z92 1)⟩,⟨(R u16 Z781 16),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u94 Z1545 94),Z3563,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u104 (R u72 Z2056 72) 104),Z4448,(R u104 (R u72 Z2056 72) 104),(R u104 (R u72 Z2056 72) 104)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z2632,(R (R (R (R Z6910 u6 6) u44 44) u70 70) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u27 Z945 27),(R (R Z3102 u108 108) u123 123),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z3746,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2170,Z4564,Z2170,Z2170⟩⟩,⟨⟨Z496,Z2684,(R (R Z7032 u6 6) u70 70),Z496⟩,⟨(R (R Z1198 u85 85) u88 88),(R u118 (R u94 Z3204 94) 118),(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z1834,Z3875,Z1834,Z1834⟩,⟨(R u101 Z2320 101),(R Z4680 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩⟩⟩,⟨⟨⟨Z35,Z2415,(R Z5141 u32 32),Z35⟩,⟨(R u16 Z675 16),Z2837,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R u91 Z1424 91),Z3386,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z1974 37),Z4296,(R u37 Z1974 37),(R u37 Z1974 37)⟩⟩,⟨⟨(R u65 Z118 65),Z2541,(R Z5783 u56 56),(R u65 Z118 65)⟩,⟨(R (R u16 (R Z803 u8 8) 16) u32 32),(R u57 Z2955 57),(R (R u16 (R Z803 u8 8) 16) u32 32),(R (R u16 (R Z803 u8 8) 16) u32 32)⟩,⟨(R u91 Z1584 91),Z3589,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u121 Z2096 121),(R Z4520 u32 32),(R u121 Z2096 121),(R u121 Z2096 121)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z2646 u123 123),(R (R Z6992 u6 6) u70 70),(R (R Z323 u5 5) u8 8)⟩,⟨(R u91 Z980 91),(R u121 Z3136 121),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1737 u38 38),Z3754,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2221 u108 108) u123 123),(R Z4576 u56 56),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩⟩,⟨⟨Z510,Z2691,(R (R Z7378 u44 44) u108 108),Z510⟩,⟨(R u94 (R u82 Z1344 82) 94),(R (R Z3259 u123 123) u128 128),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨Z1854,Z4084,Z1854,Z1854⟩,⟨(R Z2353 u38 38),Z4700,(R Z2353 u38 38),(R Z2353 u38 38)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2361,(R Z4720 u56 56),(R u1 Z16 1)⟩,⟨(R u91 Z558 91),(R u118 (R u101 Z2734 101) 118),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1381 91),(R u64 Z3270 64),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z4146 u32 32),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩⟩,⟨⟨(R u82 (R u65 Z64 65) 82),Z2435,(R (R Z5369 u32 32) u56 56),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u94 Z716 94),Z2856,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u91 Z1430 91),Z3443,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z1996 101),(R Z4378 u32 32),(R u101 Z1996 101),(R u101 Z1996 101)⟩⟩,⟨⟨Z161,(R u118 (R u82 Z2585 82) 118),(R (R Z6725 u6 6) u70 70),Z161⟩,⟨(R u82 Z929 82),(R u121 Z2977 121),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u91 Z1598 91),Z3641,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2135,(R (R Z4540 u32 32) u56 56),Z2135,Z2135⟩⟩,⟨⟨(R u1 Z411 1),Z2656,(R (R Z7005 u6 6) u70 70),(R u1 Z411 1)⟩,⟨Z1148,Z3158,Z1148,Z1148⟩,⟨Z1813,Z3824,Z1813,Z1813⟩,⟨(R u101 Z2304 101),Z4612,(R u101 Z2304 101),(R u101 Z2304 101)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z2377 u102 102),(R Z4910 u32 32),(R u65 Z23 65)⟩,⟨(R (R Z614 u80 80) u108 108),(R u118 (R (R Z2802 u86 86) u102 102) 118),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z3351,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u101 Z1901 101),Z4192,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u82 (R u65 Z71 65) 82),(R u64 (R u16 Z2451 16) 64),(R Z5412 u56 56),(R u82 (R u65 Z71 65) 82)⟩,⟨Z761,(R u121 Z2932 121),Z761,Z761⟩,⟨(R u94 Z1538 94),Z3470,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u101 Z2000 101),Z4416,(R u101 Z2000 101),(R u101 Z2000 101)⟩⟩,⟨⟨(R Z167 u8 8),Z2621,(R (R Z6864 u44 44) u108 108),(R Z167 u8 8)⟩,⟨(R u82 Z933 82),(R (R (R Z3099 u108 108) u123 123) u128 128),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z3663,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2165 u108 108),(R Z4548 u32 32),(R Z2165 u108 108),(R Z2165 u108 108)⟩⟩,⟨⟨Z478,(R Z2670 u56 56),(R (R (R (R Z7020 u6 6) u44 44) u70 70) u108 108),Z478⟩,⟨(R u21 Z1164 21),(R u118 Z3201 118),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z1821,Z3859,Z1821,Z1821⟩,⟨(R u101 Z2313 101),Z4668,(R u101 Z2313 101),(R u101 Z2313 101)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2404,(R Z5053 u56 56),(R u65 Z32 65)⟩,⟨Z670,Z2806,Z670,Z670⟩,⟨(R u27 Z1403 27),Z3382,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z1971 37),(R Z4272 u32 32),(R u37 Z1971 37),(R u37 Z1971 37)⟩⟩,⟨⟨(R u1 Z101 1),(R u121 Z2525 121),(R Z5562 u56 56),(R u1 Z101 1)⟩,⟨(R u16 Z784 16),Z2946,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u94 (R Z1547 u86 86) 94),Z3564,(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u104 (R u72 Z2057 72) 104),(R Z4456 u56 56),(R u104 (R u72 Z2057 72) 104),(R u104 (R u72 Z2057 72) 104)⟩⟩,⟨⟨Z300,(R Z2641 u123 123),(R (R Z6911 u6 6) u70 70),Z300⟩,⟨(R u27 Z954 27),(R (R (R Z3103 u108 108) u123 123) u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,Z3749,Z1726,Z1726⟩,⟨Z2207,Z4568,Z2207,Z2207⟩⟩,⟨⟨Z500,Z2686,(R (R Z7061 u44 44) u108 108),Z500⟩,⟨(R u24 (R u22 Z1202 22) 24),Z3211,(R u24 (R u22 Z1202 22) 24),(R u24 (R u22 Z1202 22) 24)⟩,⟨(R u104 Z1845 104),Z3881,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u101 Z2322 101),Z4684,(R u101 Z2322 101),(R u101 Z2322 101)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2418,(R Z5189 u56 56),(R u1 Z37 1)⟩,⟨Z678,Z2839,Z678,Z678⟩,⟨(R u91 Z1425 91),Z3388,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z4300 u56 56),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩⟩,⟨⟨(R u65 Z125 65),(R u82 Z2571 82),(R Z5784 u56 56),(R u65 Z125 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u121 Z2973 121),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1585 91),Z3613,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u121 Z2102 121),(R Z4528 u32 32),(R u121 Z2102 121),(R u121 Z2102 121)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z2647,(R (R (R (R Z6994 u6 6) u44 44) u70 70) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨Z985,(R u121 Z3137 121),Z985,Z985⟩,⟨(R Z1761 u102 102),Z3756,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2276,Z4580,Z2276,Z2276⟩⟩,⟨⟨(R u27 Z518 27),Z2693,Z7737,(R u27 Z518 27)⟩,⟨(R u94 (R u82 Z1350 82) 94),(R (R Z3260 u123 123) u128 128),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨(R u104 Z1856 104),Z4100,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2354 u38 38),Z4704,(R Z2354 u38 38),(R Z2354 u38 38)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9871 ok9871)
